#pragma once
/// @file
/// Crane bug: compile error, "no viable conversion from 'd\<d\<uint64_t\>\>' to
/// 'const d\<std::shared_ptr\<d\<uint64_t\>\>\>'". `f` becomes a member
/// function of `d`, and its parameter of type `d (d A)` is declared, inside
/// `d`, as `const d<std::shared_ptr<d<A>>> &`: the box of a field of an
/// incomplete type, where the caller passes a `d<d<A>>`. So does `onto`, which
/// joins. The type `e` must come first: without it `f` is a function outside
/// `d`, and compiles. Found by cranefuzz round 55 (FZ_ADT). Expected: compiles;
/// `t_f = 9`, `t_onto = 2`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct MethodParamAtOwnType {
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

  template <typename A> struct d {
    // TYPES
    struct K0 {};

    struct K2 {
      A a0;
      std::shared_ptr<d<A>> a1;
    };

    using variant_t = std::variant<K0, K2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(K0 _v) : v_(_v) {}

    explicit d(K2 _v) : v_(std::move(_v)) {}

    static d<A> k0() { return d<A>(K0{}); }

    static d<A> k2(A a0, crane::shared_child_slot<d<A>> a1) {
      return d<A>(K2{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~d() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<d<A>> {
        if (auto *_alt = std::get_if<K2>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<d<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    d(const d &) = default;
    d &operator=(const d &) = default;
    d(d &&) = default;
    d &operator=(d &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t len() const {
      std::size_t _pending = 0;
      const d<A> *cur = this;
      while (const auto *k = std::get_if<K2>(&cur->v())) {
        const auto &[_, r] = *k;
        ++_pending;
        cur = r.get();
      }
      return _pending;
    }

    d<A> onto(const d<std::shared_ptr<d<A>>> &a) const {
      return this->app(join<A>(a, d<A>::k0()));
    }

    d<A> app(d<A> a) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<d<A>> _root{};
      std::shared_ptr<d<A>> *_write = nullptr;
      const d<A> *cur = this;
      while (const auto *k = std::get_if<K2>(&cur->v())) {
        const auto &[x, r] = *k;
        auto _cell = K2(x, nullptr);
        d<A> &_node =
            _write ? *(*_write = std::make_shared<d<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<K2>(_node.v_mut()).a1;
        cur = r.get();
      }
      auto _value = std::move(a);
      (_write ? *(*_write = std::make_shared<d<A>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    uint64_t f(const d<std::shared_ptr<d<A>>> &a) const {
      if (std::holds_alternative<typename d<d<A>>::K0>(a.v())) {
        return 3;
      }
      return 9;
    }

    template <typename T1, typename F> T1 d_rec(T1 k0, F &&k2) const {
      return this->template d_rect<T1>(std::move(k0), k2);
    }

    template <typename T1, typename F> T1 d_rect(T1 k0, F &&k2) const {
      const d<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const d<A> *_self;
      };

      struct _after_d_rect {
        A a;
        std::shared_ptr<d<A>> d1;
      };

      using _frame = std::variant<_call, _after_d_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<K0>(_self->v())) {
            _result = k0;
          } else {
            const auto &[a, d1] = std::get<K2>(_self->v());
            _stack.emplace_back(_after_d_rect{a, d1});
            _stack.emplace_back(_call{d1.get()});
          }
        } else {
          auto [a, d1] = std::move(std::get<_after_d_rect>(_popped));
          _stack.pop_back();
          _result = k2(a, *d1, std::move(_result));
        }
      }
      return _result;
    }
  };

  template <typename A> static d<A> join(const d<d<A>> &a, d<A> t) {
    if (std::holds_alternative<typename d<d<A>>::K0>(a.v())) {
      return t;
    }
    const auto &[x, r] = std::get<typename d<d<A>>::K2>(a.v());
    return x.app(join<A>(*r, std::move(t)));
  }

  static inline const uint64_t t_f =
      d<uint64_t>::k2(1, d<uint64_t>::k0())
          .f(d<d<uint64_t>>::k2(d<uint64_t>::k2(2, d<uint64_t>::k0()),
                                d<d<uint64_t>>::k0()));
  static inline const uint64_t t_onto =
      d<uint64_t>::k2(1, d<uint64_t>::k0())
          .onto(d<d<uint64_t>>::k2(d<uint64_t>::k2(2, d<uint64_t>::k0()),
                                   d<d<uint64_t>>::k0()))
          .len();
};
