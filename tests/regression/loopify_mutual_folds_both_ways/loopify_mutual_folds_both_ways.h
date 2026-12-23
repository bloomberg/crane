#pragma once
/// @file
/// Under `Loopify`, two mutual functions each folding over lists of both types,
/// as definitions (`oa`) and as a local fixpoint (`h`): the machine of each
/// takes in a fold that calls it, never one that only calls the other. Next to
/// `loopify_mutual_fold_resume_plan`. Expected: `t1` and `t2` are 151.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b0, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b0);
    }
    return cur_a0;
  }
};

struct LoopifyMutualFoldsBothWays {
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

    struct A2 {
      std::shared_ptr<std::optional<b>> a0;
    };

    using variant_t = std::variant<A0, A1, A2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    a() {}

    explicit a(A0 _v) : v_(std::move(_v)) {}

    explicit a(A1 _v) : v_(std::move(_v)) {}

    explicit a(A2 _v) : v_(std::move(_v)) {}

    static a a0(List<b> a0_0) {
      return a(A0{std::make_shared<List<b>>(std::move(a0_0))});
    }

    static a a1(List<a> a0) {
      return a(A1{std::make_shared<List<a>>(std::move(a0))});
    }

    static a a2(std::optional<b> a0) {
      return a(A2{std::make_shared<std::optional<b>>(std::move(a0))});
    }

    // MANIPULATORS
    ~a() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<A0>(v_mut())) {
        return;
      }
      if (std::holds_alternative<A2>(v_mut())) {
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

    struct B2 {
      std::shared_ptr<b> a0;
      std::shared_ptr<List<a>> a1;
      std::shared_ptr<List<b>> a2;
    };

    using variant_t = std::variant<B1, B2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    b() {}

    explicit b(B1 _v) : v_(std::move(_v)) {}

    explicit b(B2 _v) : v_(std::move(_v)) {}

    static b b1(a a0) { return b(B1{std::make_shared<a>(std::move(a0))}); }

    static b b2(crane::shared_child_slot<b> a0, List<a> a1, List<b> a2) {
      return b(B2{a0.take(), std::make_shared<List<a>>(std::move(a1)),
                  std::make_shared<List<b>>(std::move(a2))});
    }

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
        if (auto *_alt = std::get_if<B2>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a2.get();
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
            _alt->a2.reset();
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
              if (auto *_alt = std::get_if<a::A2>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  std::atomic_thread_fence(std::memory_order_acquire);
                  if (_alt->a0->has_value()) {
                    _stack.push_back(
                        std::make_shared<b>(std::move(*(*_alt->a0))));
                  }
                  _alt->a0.reset();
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

  template <typename P, typename F, typename G, typename H>
  static P a_rect(F &&a0, G &&a1, H &&a2, const a &a3) {
    if (std::holds_alternative<a::A0>(a3.v())) {
      const auto &[l] = std::get<a::A0>(a3.v());
      return a0(*l);
    } else if (std::holds_alternative<a::A1>(a3.v())) {
      const auto &[l] = std::get<a::A1>(a3.v());
      return a1(*l);
    } else {
      const auto &[o] = std::get<a::A2>(a3.v());
      return a2(*o);
    }
  }

  template <typename P, typename F, typename G, typename H>
  static P a_rec(F &&a0, G &&a1, H &&a2, const a &a3) {
    return a_rect<P>(a0, a1, a2, a3);
  }

  template <typename P, typename F, typename G>
  static P b_rect(F &&b1, G &&b2, const b &b0) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const b *b0;
    };

    struct _after_b_rect {
      std::shared_ptr<b> b3;
      std::shared_ptr<List<a>> l;
      std::shared_ptr<List<b>> l0;
    };

    using _frame = std::variant<_call, _after_b_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&b0});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const b &b0 = *std::get<_call>(_popped).b0;
        _stack.pop_back();
        if (std::holds_alternative<b::B1>(b0.v())) {
          const auto &[a0] = std::get<b::B1>(b0.v());
          _result = b1(*a0);
        } else {
          const auto &[b3, l, l0] = std::get<b::B2>(b0.v());
          _stack.emplace_back(_after_b_rect{b3, l, l0});
          _stack.emplace_back(_call{b3.get()});
        }
      } else {
        auto [b3, l, l0] = std::move(std::get<_after_b_rect>(_popped));
        _stack.pop_back();
        _result = b2(*b3, std::move(_result), *l, *l0);
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G>
  static P b_rec(F &&b1, G &&b2, const b &b0) {
    return b_rect<P>(b1, b2, b0);
  }

  static uint64_t h(uint64_t k, const a &t0);
  static uint64_t oa(const a &t);
  static uint64_t ob(const b &t);
  static inline const a v =
      a::a0(List<b>::cons(
          b::b1(a::a1(List<a>::cons(
              a::a2(std::optional<b>()),
              List<a>::cons(a::a0(List<b>::nil()), List<a>::nil())))),
          List<b>::cons(b::b2(
              b::b1(a::a2(std::optional<b>())),
              List<a>::cons(
                  a::a1(List<a>::nil()),
                  List<a>::cons(a::a2(std::optional<b>()), List<a>::nil())),
              List<b>::cons(
                  b::b1(a::a2(
                      std::make_optional<b>(b::b1(a::a1(List<a>::nil()))))),
                  List<b>::nil())),
                        List<b>::nil())));
  static inline const uint64_t t1 = h(6, v);
  static inline const uint64_t t2 = oa(v);
};
