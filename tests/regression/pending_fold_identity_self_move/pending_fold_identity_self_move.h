#pragma once
/// @file
/// The recursive call of `f` is bound to `v` and folded over a constant empty
/// list, which leaves `v`: nothing is done after the call, so the loop counts
/// no pending work and returns the base case's value. The type `e` comes first
/// so that `f` is a member function of `d`. Expected: `t = 1`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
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
};

struct PendingFoldIdentitySelfMove {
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

  struct d {
    // TYPES
    struct K {
      List<uint64_t> a0;
    };

    struct L {
      std::shared_ptr<d> a0;
    };

    using variant_t = std::variant<K, L>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(K _v) : v_(std::move(_v)) {}

    explicit d(L _v) : v_(std::move(_v)) {}

    static d k(List<uint64_t> a0) { return d(K{std::move(a0)}); }

    static d l(crane::shared_child_slot<d> a0) { return d(L{a0.take()}); }

    // MANIPULATORS
    ~d() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<d> {
        if (auto *_alt = std::get_if<L>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<d> _cur = _next(v_mut());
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

    List<uint64_t> f() const {
      const d *cur = this;
      while (true) {
        if (std::holds_alternative<K>(cur->v())) {
          const auto &[l] = std::get<K>(cur->v());
          return l;
        } else {
          const auto &[u] = std::get<L>(cur->v());
          cur = u.get();
        }
      }
    }

    template <typename P, typename F, typename G> P d_rec(F &&k, G &&l) const {
      return this->template d_rect<P>(k, l);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const List<uint64_t> &>
    P d_rect(F &&k, G &&l) const {
      const d *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const d *_self;
      };

      struct _after_d_rect {
        std::shared_ptr<d> d1;
      };

      using _frame = std::variant<_call, _after_d_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<K>(_self->v())) {
            const auto &[l0] = std::get<K>(_self->v());
            _result = k(l0);
          } else {
            const auto &[d1] = std::get<L>(_self->v());
            _stack.emplace_back(_after_d_rect{d1});
            _stack.emplace_back(_call{d1.get()});
          }
        } else {
          auto [d1] = std::move(std::get<_after_d_rect>(_popped));
          _stack.pop_back();
          _result = l(*d1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static constexpr uint64_t t = 1;
};
