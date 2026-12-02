#pragma once
/// @file
/// Crane bug: a local was moved at a read that is not its last. Translation
/// decides a move from the continuation in front of the read, and a let's
/// right-hand side, or a match standing in an argument, does not see what reads
/// the variable after the let or beside the argument; nor does a read see the
/// uses of a lifted polymorphic helper, which pass what it closes over at each
/// call. Each definition below moved `s` (or `n`) into `grow` (or the helper),
/// which takes it by value, and then read the moved-from value: a segfault.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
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

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = l1.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct ListDef {
  template <typename A> static List<A> repeat(const A &x, uint64_t n);
};

struct MoveReadOutsideRegion {
  static List<uint64_t> grow(List<uint64_t> l);
  /// A two-way case in an argument, read again beside it.
  static uint64_t if_in_argument(List<uint64_t> l);
  /// A two-way case in a let's right-hand side, read again after the let.
  static uint64_t if_in_let(List<uint64_t> l, bool b);
  /// A match in a let's right-hand side, read again after the let.
  static uint64_t match_in_let(List<uint64_t> l);
  /// A two-way case beside a read in the same call.
  static uint64_t if_beside(List<uint64_t> l, bool b);
  /// A match beside a read in the same call.
  static uint64_t match_beside(List<uint64_t> l);

  template <typename T1>
  static uint64_t helper_twice_crane_aux(const T1 a, const uint64_t n) {
    return ListDef::repeat<T1>(a, n).length();
  }

  /// A polymorphic local helper closing over @p n, used twice.
  static uint64_t helper_twice(uint64_t n, bool b);
  static inline const uint64_t r_if_in_argument =
      if_in_argument(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())));
  static inline const uint64_t r_if_in_let = if_in_let(
      List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())),
      true);
  static inline const uint64_t r_match_in_let =
      match_in_let(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())));
  static inline const uint64_t r_if_beside = if_beside(
      List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())),
      true);
  static inline const uint64_t r_match_beside =
      match_beside(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())));
  static inline const uint64_t r_helper_twice = helper_twice(2, true);
};

template <typename A> List<A> ListDef::repeat(const A &x, uint64_t n) {
  if (n == 0) {
    return List<A>::nil();
  }
  uint64_t k = n - 1;
  return List<A>::cons(x, repeat<A>(x, k));
}
