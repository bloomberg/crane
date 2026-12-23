#pragma once
/// @file
/// Of the mutual `oa` and `ob` under `Loopify`, `ob` folds over a `list a`
/// calling `oa` and calls itself: its machine leaves the fold, and owns the `t`
/// it matches. Next to `loopify_mutual_fold_resume_plan`. Found by cranefuzz
/// (FZ_ADT). Expected: compiles; `t = 48`.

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
};

struct LoopifyMutualMatchConstParam {
  struct a;
  struct b;

  struct a {
    // TYPES
    struct A1 {
      std::shared_ptr<std::optional<b>> a0;
    };

    using variant_t = std::variant<A1>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    a() {}

    explicit a(A1 _v) : v_(std::move(_v)) {}

    static a a1(std::optional<b> a0) {
      return a(A1{std::make_shared<std::optional<b>>(std::move(a0))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct b {
    // TYPES
    struct B0 {
      std::shared_ptr<List<a>> a0;
    };

    struct B1 {
      std::shared_ptr<b> a0;
      std::shared_ptr<std::optional<b>> a1;
    };

    struct B2 {
      std::pair<uint64_t, bool> a0;
    };

    using variant_t = std::variant<B0, B1, B2>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    b() {}

    explicit b(B0 _v) : v_(std::move(_v)) {}

    explicit b(B1 _v) : v_(std::move(_v)) {}

    explicit b(B2 _v) : v_(std::move(_v)) {}

    static b b0(List<a> a0) {
      return b(B0{std::make_shared<List<a>>(std::move(a0))});
    }

    static b b1(crane::shared_child_slot<b> a0, std::optional<b> a1) {
      return b(B1{a0.take(),
                  std::make_shared<std::optional<b>>(std::move(a1))});
    }

    static b b2(std::pair<uint64_t, bool> a0) { return b(B2{a0}); }

    // MANIPULATORS
    ~b() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<B0>(v_mut())) {
        return;
      }
      if (std::holds_alternative<B2>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<b>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<B1>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            if (_alt->a1->has_value()) {
              _stack.push_back(std::make_shared<b>(std::move(*(*_alt->a1))));
            }
            _alt->a1.reset();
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

    b(const b &) = default;
    b &operator=(const b &) = default;
    b(b &&) = default;
    b &operator=(b &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F> static P a_rect(F &&a1, const a &a0) {
    const auto &[o] = std::get<a::A1>(a0.v());
    return a1(*o);
  }

  template <typename P, typename F> static P a_rec(F &&a1, const a &a0) {
    return a_rect<P>(a1, a0);
  }

  template <typename P, typename F, typename G, typename H>
    requires std::is_invocable_r_v<P, H &, const std::pair<uint64_t, bool> &>
  static P b_rect(F &&b0, G &&b1, H &&b2, const b &b3) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const b *b3;
    };

    struct _after_b_rect {
      std::shared_ptr<b> b4;
      std::shared_ptr<std::optional<b>> o;
    };

    using _frame = std::variant<_call, _after_b_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&b3});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const b &b3 = *std::get<_call>(_popped).b3;
        _stack.pop_back();
        if (std::holds_alternative<b::B0>(b3.v())) {
          const auto &[l] = std::get<b::B0>(b3.v());
          _result = b0(*l);
        } else if (std::holds_alternative<b::B1>(b3.v())) {
          const auto &[b4, o] = std::get<b::B1>(b3.v());
          _stack.emplace_back(_after_b_rect{b4, o});
          _stack.emplace_back(_call{b4.get()});
        } else {
          const auto &[p] = std::get<b::B2>(b3.v());
          _result = b2(p);
        }
      } else {
        auto [b4, o] = std::move(std::get<_after_b_rect>(_popped));
        _stack.pop_back();
        _result = b1(*b4, std::move(_result), *o);
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G, typename H>
  static P b_rec(F &&b0, G &&b1, H &&b2, const b &b3) {
    return b_rect<P>(b0, b1, b2, b3);
  }

  static uint64_t oa(const a &t0);
  static uint64_t ob(const b &t0);
  static inline const uint64_t t =
      ob(b::b1(b::b2(std::make_pair(UINT64_C(3), true)), std::optional<b>()));
};
