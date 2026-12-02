#pragma once
/// @file
/// Found by Ephyra round 31. A polymorphic helper instantiated at a function
/// type and handed to `id`, whose argument is a box: the lambda argument of the
/// helper is a closure whose result its body does not write (`auto`). The C++
/// was right, but under `CRANE_CHECK_IR` the typed fit check found
/// `closure (nat)->auto` unrelated to the slot `fn(nat)->nat` and stopped
/// extraction.
///
/// Fixed: `auto`, a type C++ deduces, is undecided in `Coerce.unrelated`, as a
/// box is.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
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
};

struct Datatypes {
  template <typename A> static A id(A x);
};

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct FitClosureAutoResult {
  struct pt {
    uint64_t px;
    bool py;
  };

  template <typename A> static A pick(bool b, A x, A y) {
    if (b) {
      return x;
    }
    return y;
  }

  template <typename A> static A hd_or(A d, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    } else {
      const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
      return x;
    }
  }

  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, A> &&
             std::is_invocable_r_v<A, F0 &, const A &>
  static A twice(F0 &&f, const A &x) {
    return f(f(x));
  }

  template <typename A> static A nth_or(const List<A> &l, uint64_t n, A d) {
    return ListDef::nth<A>(n, l, std::move(d));
  }

  static inline const uint64_t via_hd_or =
      Datatypes::id<crane::fn<uint64_t(uint64_t)>>(
          hd_or<crane::fn<uint64_t(uint64_t)>>(
              [](uint64_t) { return UINT64_C(3); },
              List<crane::fn<uint64_t(uint64_t)>>::nil()))(UINT64_C(0));
  static inline const uint64_t via_twice =
      Datatypes::id<crane::fn<uint64_t(uint64_t)>>(
          twice<crane::fn<uint64_t(uint64_t)>>(
              [](crane::fn<uint64_t(uint64_t)>) {
                return [](uint64_t) { return UINT64_C(4); };
              },
              [](uint64_t) { return UINT64_C(0); }))(UINT64_C(0));
  static inline const uint64_t via_nth_or =
      Datatypes::id<crane::fn<pt(uint64_t)>>(nth_or<crane::fn<pt(uint64_t)>>(
          List<crane::fn<pt(uint64_t)>>::nil(), 0,
          [](uint64_t) { return pt{UINT64_C(5), true}; }))(UINT64_C(0)).px;
  static inline const bool via_pick =
      Datatypes::id<crane::fn<bool(uint64_t)>>(pick<crane::fn<bool(uint64_t)>>(
          true,
          [](uint64_t) { return true; },
          [](uint64_t) { return false; }))(UINT64_C(0));
};

template <typename A> A Datatypes::id(A x) { return x; }

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  if (n == 0) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
      return x;
    }
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
      return nth<A>(m, *l_, std::move(default_));
    }
  }
}
