#pragma once
/// @file
/// `Set Crane BoxedFields`: a constructor field whose type is an inductive is
/// stored behind the recursive-field smart pointer, and one typed by a
/// parameter as `crane::field<T>`, boxed where copying `T` is not cheap. Covers
/// an inductive held by another, a list of them (built by tail modulo cons),
/// custom-mapped option and pair fields, a recursive type holding a
/// non-recursive one, loopified traversals that read the boxed fields, and a
/// parameter field instantiated both ways.

#include "crane_fn.h"
#include "field.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    crane::field<A> a;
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

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{crane::field<A>(std::move(a)), l.take()});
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
    requires std::is_invocable_r_v<T1, F &, T1 &&, A>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), crane::unbox(b));
    }
    return cur_a0;
  }
};

struct BoxedFields {
  struct point {
    // DATA
    uint64_t a0;
    uint64_t a1;

    // ACCESSORS
    point clone() const { return {a0, a1}; }

    // CREATORS
    static point pt(uint64_t a0, uint64_t a1) { return {a0, a1}; }

    uint64_t py() const {
      const auto &[_, y] = *this;
      return y;
    }

    uint64_t px() const {
      const auto &[x, _] = *this;
      return x;
    }

    template <typename P, typename F> P point_rec(F &&pt) const {
      return this->template point_rect<P>(pt);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &, const uint64_t &>
    P point_rect(F &&pt) const {
      const auto &[n, n0] = *this;
      return pt(n, n0);
    }
  };

  struct shape {
    // TYPES
    struct Circle {
      std::shared_ptr<point> a0;
      uint64_t a1;
    };

    struct Poly {
      std::shared_ptr<List<point>> a0;
    };

    struct Tagged {
      std::shared_ptr<std::optional<point>> a0;
      std::shared_ptr<std::pair<uint64_t, point>> a1;
    };

    using variant_t = std::variant<Circle, Poly, Tagged>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    shape() {}

    explicit shape(Circle _v) : v_(std::move(_v)) {}

    explicit shape(Poly _v) : v_(std::move(_v)) {}

    explicit shape(Tagged _v) : v_(std::move(_v)) {}

    static shape circle(point a0, uint64_t a1) {
      return shape(Circle{std::make_shared<point>(std::move(a0)), a1});
    }

    static shape poly(List<point> a0) {
      return shape(Poly{std::make_shared<List<point>>(std::move(a0))});
    }

    static shape Tagged_(std::optional<point> a0,
                         std::pair<uint64_t, point> a1) {
      return shape(
          Tagged{std::make_shared<std::optional<point>>(std::move(a0)),
                 std::make_shared<std::pair<uint64_t, point>>(std::move(a1))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t weight() const {
      if (std::holds_alternative<Circle>(this->v())) {
        const auto &[c, r] = std::get<Circle>(this->v());
        return c->px() + c->py() + r;
      } else if (std::holds_alternative<Poly>(this->v())) {
        const auto &[ps] = std::get<Poly>(this->v());
        return ps->template fold_left<uint64_t>(
            [](uint64_t acc, const point &p) { return acc + p.px() + p.py(); },
            UINT64_C(0));
      } else {
        const auto &[o, p0] = std::get<Tagged>(this->v());
        const auto &[n, p] = *p0;
        return n + p.px() + [&]() -> uint64_t {
          if ((*o).has_value()) {
            const point &q = **o;
            return q.py();
          }
          return 0;
        }();
      }
    }
  };

  template <typename P, typename F, typename G, typename H>
  static P shape_rect(F &&circle, G &&poly, H &&tagged0, const shape &s) {
    if (std::holds_alternative<shape::Circle>(s.v())) {
      const auto &[p, n] = std::get<shape::Circle>(s.v());
      return circle(*p, n);
    } else if (std::holds_alternative<shape::Poly>(s.v())) {
      const auto &[l] = std::get<shape::Poly>(s.v());
      return poly(*l);
    } else {
      const auto &[o, p] = std::get<shape::Tagged>(s.v());
      return tagged0(*o, *p);
    }
  }

  template <typename P, typename F, typename G, typename H>
  static P shape_rec(F &&circle, G &&poly, H &&tagged0, const shape &s) {
    return shape_rect<P>(circle, poly, tagged0, s);
  }

  static List<point> shift(uint64_t d, const List<point> &ps);

  struct scene {
    // TYPES
    struct Empty {};

    struct Layer {
      std::shared_ptr<shape> a0;
      std::shared_ptr<scene> a1;
    };

    using variant_t = std::variant<Empty, Layer>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    scene() {}

    explicit scene(Empty _v) : v_(_v) {}

    explicit scene(Layer _v) : v_(std::move(_v)) {}

    static scene empty() { return scene(Empty{}); }

    static scene layer(shape a0, crane::shared_child_slot<scene> a1) {
      return scene(Layer{std::make_shared<shape>(std::move(a0)), a1.take()});
    }

    static scene of(std::initializer_list<shape> xs) {
      scene l = scene::empty();
      for (auto &x : std::views::reverse(xs)) {
        l = scene::layer(x, std::move(l));
      }
      return l;
    }

    // MANIPULATORS
    ~scene() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<scene> {
        if (auto *_alt = std::get_if<Layer>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<scene> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    scene(const scene &) = default;
    scene &operator=(const scene &) = default;
    scene(scene &&) = default;
    scene &operator=(scene &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    scene move_all(uint64_t d) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<scene> _root{};
      std::shared_ptr<scene> *_write = nullptr;
      const scene *cur = this;
      while (const auto *l = std::get_if<Layer>(&cur->v())) {
        const auto &[t, rest] = *l;
        if (std::holds_alternative<shape::Circle>(t->v())) {
          const auto &[p, r] = std::get<shape::Circle>(t->v());
          const auto &[x, y] = *p;
          auto _cell = Layer(
              std::make_shared<shape>(shape::circle(point::pt(x + d, y), r)),
              nullptr);
          scene &_node =
              _write ? *(*_write = std::make_shared<scene>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<Layer>(_node.v_mut()).a1;
          cur = rest.get();
        } else if (std::holds_alternative<shape::Poly>(t->v())) {
          const auto &[ps] = std::get<shape::Poly>(t->v());
          auto _cell = Layer(
              std::make_shared<shape>(shape::poly(shift(d, *ps))), nullptr);
          scene &_node =
              _write ? *(*_write = std::make_shared<scene>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<Layer>(_node.v_mut()).a1;
          cur = rest.get();
        } else {
          auto _cell =
              Layer(std::make_shared<std::decay_t<decltype(*t)>>(*t), nullptr);
          scene &_node =
              _write ? *(*_write = std::make_shared<scene>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<Layer>(_node.v_mut()).a1;
          cur = rest.get();
        }
      }
      auto _value = scene::empty();
      (_write ? *(*_write = std::make_shared<scene>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    uint64_t total() const {
      const scene *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const scene *_self;
      };

      struct _after_total {
        std::shared_ptr<shape> sh;
      };

      using _frame = std::variant<_call, _after_total>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Empty>(_self->v())) {
            _result = 0;
          } else {
            const auto &[sh, rest] = std::get<Layer>(_self->v());
            _stack.emplace_back(_after_total{sh});
            _stack.emplace_back(_call{rest.get()});
          }
        } else {
          auto [sh] = std::move(std::get<_after_total>(_popped));
          _stack.pop_back();
          _result = sh->weight() + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F> P scene_rec(P empty, F &&layer) const {
      return this->template scene_rect<P>(std::move(empty), layer);
    }

    template <typename P, typename F> P scene_rect(P empty, F &&layer) const {
      const scene *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const scene *_self;
      };

      struct _after_scene_rect {
        std::shared_ptr<shape> s0;
        std::shared_ptr<scene> s1;
      };

      using _frame = std::variant<_call, _after_scene_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Empty>(_self->v())) {
            _result = empty;
          } else {
            const auto &[s0, s1] = std::get<Layer>(_self->v());
            _stack.emplace_back(_after_scene_rect{s0, s1});
            _stack.emplace_back(_call{s1.get()});
          }
        } else {
          auto [s0, s1] = std::move(std::get<_after_scene_rect>(_popped));
          _stack.pop_back();
          _result = layer(*s0, *s1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const scene sample = scene::of({
      shape::circle(point::pt(1, 2), 3),
      shape::poly(
          List<point>::of({point::pt(1, 1), point::pt(2, 2), point::pt(3, 3)})),
      shape::Tagged_(std::make_optional<point>(point::pt(4, 5)),
                     std::make_pair(UINT64_C(6), point::pt(7, 8)))});
  static inline const uint64_t sample_total = sample.total();
  static inline const uint64_t moved_total = sample.move_all(10).total();

  /// Fields typed by a parameter: boxed or not per instantiation.
  template <typename A> struct tagged {
    // DATA
    uint64_t a0;
    A a1;

    // ACCESSORS
    tagged<A> clone() const { return {a0, a1}; }

    // CREATORS
    static tagged<A> tag(uint64_t a0, A a1) { return {a0, std::move(a1)}; }

    uint64_t tag_of() const {
      const auto &[n, _] = *this;
      return n;
    }

    A untag() const {
      const auto &[_, a] = *this;
      return crane::unbox(a);
    }

    template <typename T1, typename F> T1 tagged_rec(F &&tag) const {
      return this->template tagged_rect<T1>(tag);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const uint64_t &, A>
    T1 tagged_rect(F &&tag) const {
      const auto &[n, a] = *this;
      return tag(n, crane::unbox(a));
    }
  };

  static inline const tagged<scene> heavy = tagged<scene>::tag(1, sample);
  static inline const tagged<uint64_t> light = tagged<uint64_t>::tag(2, 40);
  static inline const uint64_t heavy_total =
      heavy.tag_of() + heavy.untag().total();
  static inline const uint64_t light_total = light.tag_of() + light.untag();
};
