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
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations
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
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, A>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), crane::unbox(b));
      }
    }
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

    template <typename P, typename F0> P point_rec(F0 &&f) const {
      return this->template point_rect<P>(f);
    }

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &,
                                     const uint64_t &>
    P point_rect(F0 &&f) const {
      const auto &[n, n0] = *this;
      return f(n, n0);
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
      if (std::holds_alternative<shape::Circle>(this->v())) {
        const auto &[c, r] = std::get<shape::Circle>(this->v());
        return c->px() + c->py() + r;
      } else if (std::holds_alternative<shape::Poly>(this->v())) {
        const auto &[ps] = std::get<shape::Poly>(this->v());
        const List<point> &ps_value = *ps;
        return ps_value.template fold_left<uint64_t>(
            [](uint64_t acc, const point &p) { return acc + p.px() + p.py(); },
            UINT64_C(0));
      } else {
        const auto &[o, p0] = std::get<shape::Tagged>(this->v());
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

  template <typename P, typename F0, typename F1, typename F2>
  static P shape_rect(F0 &&f, F1 &&f0, F2 &&f1, const shape &s) {
    if (std::holds_alternative<shape::Circle>(s.v())) {
      const auto &[p, n] = std::get<shape::Circle>(s.v());
      return f(*p, n);
    } else if (std::holds_alternative<shape::Poly>(s.v())) {
      const auto &[l] = std::get<shape::Poly>(s.v());
      return f0(*l);
    } else {
      const auto &[o, p] = std::get<shape::Tagged>(s.v());
      return f1(*o, *p);
    }
  }

  template <typename P, typename F0, typename F1, typename F2>
  static P shape_rec(F0 &&f, F1 &&f0, F2 &&f1, const shape &s) {
    return shape_rect<P>(f, f0, f1, s);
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
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<scene::Empty>(_sv.v())) {
          auto _value = scene::empty();
          (_write ? *(*_write = std::make_shared<scene>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[t, rest] = std::get<scene::Layer>(_sv.v());
          auto &&_sv0 = *t;
          if (std::holds_alternative<shape::Circle>(_sv0.v())) {
            const auto &[p, r] = std::get<shape::Circle>(_sv0.v());
            const auto &_sv1 = *p;
            const auto &[x, y] = _sv1;
            auto _cell = scene::Layer(
                std::make_shared<shape>(shape::circle(point::pt(x + d, y), r)),
                nullptr);
            scene &_node =
                _write ? *(*_write = std::make_shared<scene>(std::move(_cell)))
                       : _root.emplace(std::move(_cell));
            _write = &std::get<scene::Layer>(_node.v_mut()).a1;
            cur = rest.get();
            continue;
          } else if (std::holds_alternative<shape::Poly>(_sv0.v())) {
            const auto &[ps] = std::get<shape::Poly>(_sv0.v());
            auto _cell = scene::Layer(
                std::make_shared<shape>(shape::poly(shift(d, *ps))), nullptr);
            scene &_node =
                _write ? *(*_write = std::make_shared<scene>(std::move(_cell)))
                       : _root.emplace(std::move(_cell));
            _write = &std::get<scene::Layer>(_node.v_mut()).a1;
            cur = rest.get();
            continue;
          } else {
            auto _cell = scene::Layer(
                std::make_shared<std::decay_t<decltype(*t)>>(*t), nullptr);
            scene &_node =
                _write ? *(*_write = std::make_shared<scene>(std::move(_cell)))
                       : _root.emplace(std::move(_cell));
            _write = &std::get<scene::Layer>(_node.v_mut()).a1;
            cur = rest.get();
            continue;
          }
        }
      }
      return std::move(*_root);
    }

    uint64_t total() const {
      const scene *_self = this;

      // Explicit stack for the non-tail recursion of total.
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
          auto &&_sv = *_self;
          if (std::holds_alternative<scene::Empty>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[sh, rest] = std::get<scene::Layer>(_sv.v());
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

    template <typename P, typename F1> P scene_rec(P f, F1 &&f0) const {
      return this->template scene_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P scene_rect(P f, F1 &&f0) const {
      const scene *_self = this;

      // Explicit stack for the non-tail recursion of scene_rect.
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
          auto &&_sv = *_self;
          if (std::holds_alternative<scene::Empty>(_sv.v())) {
            _result = f;
          } else {
            const auto &[s0, s1] = std::get<scene::Layer>(_sv.v());
            _stack.emplace_back(_after_scene_rect{s0, s1});
            _stack.emplace_back(_call{s1.get()});
          }
        } else {
          auto [s0, s1] = std::move(std::get<_after_scene_rect>(_popped));
          _stack.pop_back();
          _result = f0(*s0, *s1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const scene sample = scene::layer(
      shape::circle(point::pt(UINT64_C(1), UINT64_C(2)), UINT64_C(3)),
      scene::layer(
          shape::poly(
              List<point>::cons(
                  point::pt(UINT64_C(1), UINT64_C(1)),
                  List<point>::cons(
                      point::pt(UINT64_C(2), UINT64_C(2)),
                      List<point>::cons(point::pt(UINT64_C(3), UINT64_C(3)),
                                        List<point>::nil())))),
          scene::layer(
              shape::Tagged_(
                  std::make_optional<point>(point::pt(UINT64_C(4),
                                                      UINT64_C(5))),
                  std::make_pair(UINT64_C(6),
                                 point::pt(UINT64_C(7), UINT64_C(8)))),
              scene::empty())));
  static inline const uint64_t sample_total = sample.total();
  static inline const uint64_t moved_total =
      sample.move_all(UINT64_C(10)).total();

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

    template <typename T1, typename F0> T1 tagged_rec(F0 &&f) const {
      return this->template tagged_rect<T1>(f);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const uint64_t &, A>
    T1 tagged_rect(F0 &&f) const {
      const auto &[n, a] = *this;
      return f(n, crane::unbox(a));
    }
  };

  static inline const tagged<scene> heavy =
      tagged<scene>::tag(UINT64_C(1), sample);
  static inline const tagged<uint64_t> light =
      tagged<uint64_t>::tag(UINT64_C(2), UINT64_C(40));
  static inline const uint64_t heavy_total =
      heavy.tag_of() + heavy.untag().total();
  static inline const uint64_t light_total = light.tag_of() + light.untag();
};
