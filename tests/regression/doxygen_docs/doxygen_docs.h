#pragma once
/// @file
/// Rocqdoc comments become Doxygen comments, attached by identity.
///
/// ## Markup
///
/// Every declaration kind below carries a comment: the header must write
/// each once, on its declaration, translated to Doxygen Markdown.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename A> struct List;

/// Polymorphic lists and some operations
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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
          }
        }()) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const List<A> *_loop_self = this;
    T1 _loop_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return _loop_a0;
      } else {
        const auto &[a1, a2] = std::get<typename List<A>::Cons>(_sv.v());
        _loop_self = crane_raw(a2);
        _loop_a0 = f(std::move(_loop_a0), a1);
      }
    }
  }
};

/// Things that have a size.
template <typename I, typename A>
concept Sized = requires {
  { I::size(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};

/// Something that can be scaled.
template <typename M>
concept Scalable = requires {
  typename M::t;
  { M::scale(std::declval<typename M::t>()) } -> std::same_as<typename M::t>;
};

struct DoxygenDocs {
  /// A shape: *either* of two alternatives.
  struct shape {
    // TYPES
    /// A circle of the given radius.
    struct Circle {
      uint64_t r;
    };

    /// A rectangle of the given width and height.
    struct Rect {
      uint64_t w;
      uint64_t h;
    };

    using variant_t = std::variant<Circle, Rect>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    shape() {}

    explicit shape(Circle _v) : v_(std::move(_v)) {}

    explicit shape(Rect _v) : v_(std::move(_v)) {}

    static shape circle(uint64_t r) { return shape(Circle{r}); }

    static shape rect(uint64_t w, uint64_t h) { return shape(Rect{w, h}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename F0, typename F1>
    requires std::is_invocable_r_v<T1, F0 &, const uint64_t &> &&
             std::is_invocable_r_v<T1, F1 &, const uint64_t &, const uint64_t &>
  static T1 shape_rect(F0 &&f, F1 &&f0, const shape &s) {
    if (std::holds_alternative<typename shape::Circle>(s.v())) {
      const auto &[r0] = std::get<typename shape::Circle>(s.v());
      return f(r0);
    } else {
      const auto &[w0, h0] = std::get<typename shape::Rect>(s.v());
      return f0(w0, h0);
    }
  }

  template <typename T1, typename F0, typename F1>
  static T1 shape_rec(F0 &&f, F1 &&f0, const shape &s) {
    return shape_rect<T1>(f, f0, s);
  }

  /// A point in the plane.
  struct point {
    /// Its horizontal coordinate.
    uint64_t px;
    /// Its vertical coordinate.
    uint64_t py;
  };

  /// The area of @p s, a DoxygenDocs::shape:
  /// - a `Circle` counts its radius three times over itself;
  /// - a `Rect` multiplies its sides.
  ///
  /// For example:
  /// @code
  /// area (Rect 2 3) = 6
  /// @endcode
  static uint64_t area(const shape &s);

  /// `twice f x` applies @p f to @p x twice: see DoxygenDocs::area for a use.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, const T1 &>
  static T1 twice(F0 &&f, const T1 &x) {
    return f(f(x));
  }

  /// Points are sized by their coordinates.
  struct sized_point {
    static uint64_t size(point p) { return p.px + p.py; }
  };

  static_assert(Sized<sized_point, point>);

  /// The total size of @p xs, by the instance of DoxygenDocs::Sized in scope.
  ///
  /// @tparam _tcI0 instance of class Sized
  template <typename _tcI0, typename T1>
    requires Sized<_tcI0, T1>
  static uint64_t total(const List<T1> &xs) {
    return xs.template fold_left<uint64_t>(
        [=](uint64_t acc, const T1 &x) { return acc + _tcI0::size(x); },
        UINT64_C(0));
  }

  /// Two modules declare `scale` with different comments: each keeps its own.
  struct Small {
    /// Halves @p n.
    static uint64_t scale(uint64_t n);
  };

  /// The larger of the two scales.
  struct Large {
    /// Doubles @p n.
    static uint64_t scale(uint64_t n);
  };

  /// Ordinary `nat` scaled by DoxygenDocs::Large::scale: a backslash \\ and an
  /// at \@ sign
  /// are text, not commands.
  struct NatScalable {
    using t = uint64_t;
    static uint64_t scale(uint64_t x0_);
  };
};
