#pragma once
/// @file
/// A polymorphic `f` calls its argument `a : A -> nat` on the head of an
/// indexed vector: the vector is built at `A`, the parameter's type, and not at
/// `crane::obj`. The type `e` is there so that `vhd` is a member of `vec`.
/// Expected: `t = 4`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct PolyClosureArgIndexedHead {
  template <typename A> struct vec {
    // TYPES
    struct Vnil {};

    struct Vcons {
      uint64_t n;
      A a1;
      std::shared_ptr<vec<A>> a2;
    };

    using variant_t = std::variant<Vnil, Vcons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    vec() {}

    explicit vec(Vnil _v) : v_(_v) {}

    explicit vec(Vcons _v) : v_(std::move(_v)) {}

    static vec<A> vnil() { return vec<A>(Vnil{}); }

    static vec<A> vcons(uint64_t n, A a1, crane::shared_child_slot<vec<A>> a2) {
      return vec<A>(Vcons{n, std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~vec() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<vec<A>> {
        if (auto *_alt = std::get_if<Vcons>(&_v)) {
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a2);
          }
        }
        return nullptr;
      };
      std::shared_ptr<vec<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    vec(const vec &) = default;
    vec &operator=(const vec &) = default;
    vec(vec &&) = default;
    vec &operator=(vec &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    A vhd(uint64_t) const {
      if (std::holds_alternative<Vnil>(this->v())) {
        return crane_any_cast<A>(
            ([]() -> crane::obj { throw std::logic_error("unreachable"); })());
      }
      const auto &[_, x, _] = std::get<Vcons>(this->v());
      return x;
    }

    template <typename T1, typename F>
    T1 vec_rec(T1 vnil0, F &&vcons0, uint64_t _x) const {
      return this->template vec_rect<T1>(std::move(vnil0), vcons0, _x);
    }

    template <typename T1, typename F>
    T1 vec_rect(T1 vnil0, F &&vcons0, uint64_t _x) const {
      const vec<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const vec<A> *_self;
        uint64_t _x;
      };

      struct _after_vec_rect {
        uint64_t n0;
        A a;
        std::shared_ptr<vec<A>> v0;
      };

      using _frame = std::variant<_call, _after_vec_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, _x});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, _x] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Vnil>(_self->v())) {
            _result = vnil0;
          } else {
            const auto &[n0, a, v0] = std::get<Vcons>(_self->v());
            _stack.emplace_back(_after_vec_rect{n0, a, v0});
            _stack.emplace_back(_call{v0.get(), n0});
          }
        } else {
          auto [n0, a, v0] = std::move(std::get<_after_vec_rect>(_popped));
          _stack.pop_back();
          _result = vcons0(n0, a, *v0, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct e {
    // TYPES
    struct E0 {};

    struct F {
      uint64_t a0;
    };

    using variant_t = std::variant<E0, F>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(E0 _v) : v_(_v) {}

    explicit e(F _v) : v_(std::move(_v)) {}

    static e e0() { return e(E0{}); }

    static e f(uint64_t a0) { return e(F{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename G> P e_rec(P e0, G &&f0) const {
      return this->template e_rect<P>(std::move(e0), f0);
    }

    template <typename P, typename G>
      requires std::is_invocable_r_v<P, G &, const uint64_t &>
    P e_rect(P e0, G &&f0) const {
      if (std::holds_alternative<E0>(this->v())) {
        return e0;
      }
      const auto &[n] = std::get<F>(this->v());
      return f0(n);
    }
  };

  template <typename A, typename F>
    requires std::is_invocable_r_v<uint64_t, F &, A>
  static uint64_t f(const A &da, F &&a) {
    return a(vec<A>::vcons(0, da, vec<A>::vnil()).vhd(0));
  }

  static inline const uint64_t t =
      f<uint64_t>(3, [](uint64_t x) { return x + 1; });
};
