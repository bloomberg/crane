#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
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

struct InductiveNamedList {
  struct List_ {
    // TYPES
    struct LNil {};

    struct LCons {
      uint64_t a0;
      std::shared_ptr<List_> a1;
    };

    using variant_t = std::variant<LNil, LCons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    List_() {}

    explicit List_(LNil _v) : v_(_v) {}

    explicit List_(LCons _v) : v_(std::move(_v)) {}

    static List_ lnil() { return List_(LNil{}); }

    static List_ lcons(uint64_t a0, crane::shared_child_slot<List_> a1) {
      return List_(LCons{a0, a1.take()});
    }

    // MANIPULATORS
    ~List_() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<List_> {
        if (auto *_alt = std::get_if<LCons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<List_> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    List_(const List_ &) = default;
    List_ &operator=(const List_ &) = default;
    List_(List_ &&) = default;
    List_ &operator=(List_ &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F1>
  static P List_rect(P f, F1 &&f0, const List_ &l) {
    if (std::holds_alternative<List_::LNil>(l.v())) {
      return f;
    } else {
      const auto &[n, l0] = std::get<List_::LCons>(l.v());
      return f0(n, *l0, List_rect<P>(std::move(f), f0, *l0));
    }
  }

  template <typename P, typename F1>
  static P List_rec(P f, F1 &&f0, const List_ &l) {
    return List_rect<P>(std::move(f), f0, l);
  }

  static uint64_t len(const List_ &l);
  static inline const uint64_t go =
      len(List_::lcons(UINT64_C(1), List_::lcons(UINT64_C(2), List_::lnil()))) +
      List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil()).length();
};
