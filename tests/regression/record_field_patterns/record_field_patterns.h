#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <numeric>
#include <optional>
#include <ranges>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

template <typename M>
concept HasRecord = requires {
  typename M::R;
  {
    M::mk(std::declval<uint64_t>(), std::declval<uint64_t>())
  } -> std::same_as<typename M::R>;
  { M::get_x(std::declval<typename M::R>()) } -> std::same_as<uint64_t>;
  { M::get_y(std::declval<typename M::R>()) } -> std::same_as<uint64_t>;
};

struct RecordFieldPatterns {
  struct Point {
    uint64_t px;
    uint64_t py;
  };

  static uint64_t classify_point(const Point &p);
  static uint64_t zero_x(const Point &p);

  template <typename A> static A identity(A x) { return x; }

  /// Apply a polymorphic function to a record — the record type flows through a
  /// type variable.
  static Point id_point(Point x);

  /// Polymorphic projection: the match happens inside a polymorphic context
  /// where the scrutinee's type might not be Tglob.
  template <typename A, typename B>
  static A generic_first(const std::pair<A, B> &p) {
    return p.first;
  }

  static std::pair<uint64_t, uint64_t> point_pair(const Point &p);
  static uint64_t first_coord(const Point &p);

  /// Record whose field default depends on the section variable.
  struct ScaledPoint {
    uint64_t sp_x;
    uint64_t sp_y;
  };

  static uint64_t scaled_sum(uint64_t scale, const ScaledPoint &sp);
  /// After section closing, scaled_sum is parameterized by `scale : nat`. The
  /// record type itself is NOT parameterized (scale is only used in the
  /// function body), but the function signature changes.
  static inline const uint64_t test_labeled =
      scaled_sum(3, ScaledPoint{10, 20});

  struct PointImpl {
    using R = Point;
    static Point mk(uint64_t x, uint64_t x0);
    static uint64_t get_x(const Point &p);
    static uint64_t get_y(const Point &p);
  };

  template <HasRecord M> struct UseRecord {
    static uint64_t sum_fields(typename M::R r) {
      return M::get_x(r) + M::get_y(r);
    }
  };

  using UR = UseRecord<PointImpl>;
  static inline const uint64_t test_functor = UR::sum_fields(Point{100, 200});

  struct Segment {
    Point seg_start;
    Point seg_end;
  };

  static uint64_t segment_length_sq(const Segment &s);

  struct Bounded {
    uint64_t lo;
    uint64_t hi;
    uint64_t mid;
  };

  static uint64_t bounded_range(const Bounded &b);
  static uint64_t sum_px(const List<Point> &points);
  static List<uint64_t> map_py(const List<Point> &points);
  static Point swap(const Point &p);
  static Point double_swap(const Point &p);

  struct Container {
    crane::obj elem;
    uint64_t count;
  };

  using elem_type = crane::obj;
  static uint64_t get_count(const Container &c);
  static inline const uint64_t test_container =
      get_count(Container{UINT64_C(42), UINT64_C(5)});
  static inline const uint64_t test_origin = classify_point(Point{0, 0});
  static inline const uint64_t test_y_axis = classify_point(Point{0, 5});
  static inline const uint64_t test_x_axis = classify_point(Point{3, 0});
  static inline const uint64_t test_general = classify_point(Point{3, 4});
  static inline const uint64_t test_zero_x = zero_x(Point{0, 42});
  static inline const uint64_t test_nonzero = zero_x(Point{5, 10});
  static inline const Point test_id = id_point(Point{99, 1});
  static inline const uint64_t test_seg =
      segment_length_sq(Segment{Point{1, 2}, Point{4, 6}});
  static inline const uint64_t test_sum =
      sum_px(List<Point>::of({Point{10, 0}, Point{20, 0}, Point{30, 0}}));
  static inline const List<uint64_t> test_map =
      map_py(List<Point>::of({Point{0, 1}, Point{0, 2}, Point{0, 3}}));
  static inline const Point test_swap = swap(Point{3, 7});
};
