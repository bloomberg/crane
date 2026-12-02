#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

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

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

struct ImpossibleBranchThunkCall {
  /// Matching on an indexed inductive at a fixed index leaves a branch that is
  /// impossible in Rocq. Applying its absurd eliminator is itself unreachable,
  /// so the branch must emit the throw alone rather than calling the throwing
  /// thunk's `std::any` result.
  struct tagged {
    // TYPES
    struct TN {
      uint64_t a0;
    };

    struct TL {
      List<uint64_t> a0;
    };

    using variant_t = std::variant<TN, TL>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tagged() {}

    explicit tagged(TN _v) : v_(std::move(_v)) {}

    explicit tagged(TL _v) : v_(std::move(_v)) {}

    static tagged tn(uint64_t a0) { return tagged(TN{a0}); }

    static tagged tl(List<uint64_t> a0) { return tagged(TL{std::move(a0)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F1 &, const List<uint64_t> &>
  static P tagged_rect(F0 &&f, F1 &&f0, bool, const tagged &t) {
    if (std::holds_alternative<tagged::TN>(t.v())) {
      const auto &[n] = std::get<tagged::TN>(t.v());
      return f(n);
    } else {
      const auto &[l] = std::get<tagged::TL>(t.v());
      return f0(l);
    }
  }

  template <typename P, typename F0, typename F1>
  static P tagged_rec(F0 &&f, F1 &&f0, bool _x, const tagged &t) {
    return tagged_rect<P>(f, f0, _x, t);
  }

  static uint64_t val(const tagged &t);
  static uint64_t len(const tagged &t);
  static uint64_t run(uint64_t k);
};
