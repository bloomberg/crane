#pragma once
/// @file
/// Of the mutual `oa` and `ob` under `Loopify`, `oa` folds over a `list b`
/// calling `ob`, and over a `list a` calling itself: its machine takes in the
/// second fold, which calls back into it, and leaves the first, which calls a
/// function of its own. Found by cranefuzz (FZ_ADT). Expected: extracts under
/// `CRANE_CHECK_IR`; `t = 11`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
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

struct LoopifyMutualFoldResumePlan {
  struct a;
  struct b;

  struct a {
    // TYPES
    struct A0 {
      std::shared_ptr<List<b>> a0_0;
    };

    struct A1 {
      std::shared_ptr<List<a>> a0;
    };

    using variant_t = std::variant<A0, A1>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    a() {}

    explicit a(A0 _v) : v_(std::move(_v)) {}

    explicit a(A1 _v) : v_(std::move(_v)) {}

    static a a0(List<b> a0_0) {
      return a(A0{std::make_shared<List<b>>(std::move(a0_0))});
    }

    static a a1(List<a> a0) {
      return a(A1{std::make_shared<List<a>>(std::move(a0))});
    }

    // MANIPULATORS
    ~a() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<A0>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<a>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<A1>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a0.get();
            while (std::holds_alternative<List<a>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<a>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<a>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->a0.reset();
          }
        }
      };
      _drain(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (_cur.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          _drain(_cur->v_mut());
        }
      }
    }

    a(const a &) = default;
    a &operator=(const a &) = default;
    a(a &&) = default;
    a &operator=(a &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct b {
    // TYPES
    struct B1 {
      std::shared_ptr<a> a0;
    };

    using variant_t = std::variant<B1>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    b() {}

    explicit b(B1 _v) : v_(std::move(_v)) {}

    static b b1(a a0) { return b(B1{std::make_shared<a>(std::move(a0))}); }

    // MANIPULATORS
    ~b() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<B1>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<b>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<a>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<a::A0>(&_pv)) {
                if (_alt->a0_0 && _alt->a0_0.use_count() == 1) {
                  std::atomic_thread_fence(std::memory_order_acquire);
                  auto _lp = _alt->a0_0.get();
                  while (std::holds_alternative<List<b>::Cons>(_lp->v())) {
                    auto &_lc = std::get<List<b>::Cons>(_lp->v_mut());
                    _stack.push_back(std::make_shared<b>(std::move(_lc.a)));
                    if (_lc.l && _lc.l.use_count() == 1) {
                      std::atomic_thread_fence(std::memory_order_acquire);
                      _lp = _lc.l.get();
                    } else {
                      break;
                    }
                  }
                  _alt->a0_0.reset();
                }
              }
            }
          }
        }
      }
    }

    b(const b &) = default;
    b &operator=(const b &) = default;
    b(b &&) = default;
    b &operator=(b &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
  static P a_rect(F &&a0, G &&a1, const a &a2) {
    if (std::holds_alternative<a::A0>(a2.v())) {
      const auto &[l] = std::get<a::A0>(a2.v());
      return a0(*l);
    } else {
      const auto &[l] = std::get<a::A1>(a2.v());
      return a1(*l);
    }
  }

  template <typename P, typename F, typename G>
  static P a_rec(F &&a0, G &&a1, const a &a2) {
    return a_rect<P>(a0, a1, a2);
  }

  template <typename P, typename F> static P b_rect(F &&b1, const b &b0) {
    const auto &[a0] = std::get<b::B1>(b0.v());
    return b1(*a0);
  }

  template <typename P, typename F> static P b_rec(F &&b1, const b &b0) {
    return b_rect<P>(b1, b0);
  }

  static uint64_t oa(const a &t0);
  static uint64_t ob(const b &t0);
  static inline const uint64_t t =
      oa(a::a0(List<b>::cons(b::b1(a::a1(List<a>::nil())), List<b>::nil())));
};
