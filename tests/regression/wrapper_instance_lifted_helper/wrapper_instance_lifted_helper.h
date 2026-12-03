#pragma once
/// @file
/// An instance declared in a wrapper module (`Sizes`) lifts a helper out of its
/// method. The helper used to travel through a queue the next element emptied,
/// so it was called and never declared; it now comes back from the instance's
/// generation and is emitted ahead of the instance struct.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

template <typename I, typename A>
concept Sized = requires {
  { I::size(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};

struct Sizes {
  static uint64_t twice(uint64_t n);
};

template <typename A> struct List;
template <typename T1> uint64_t sized_pair_crane_len(const List<T1> xs);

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

struct sized_pair {
  static uint64_t size(std::pair<List<uint64_t>, List<bool>> p);
};

static_assert(Sized<sized_pair, std::pair<List<uint64_t>, List<bool>>>);

template <typename T1> uint64_t sized_pair_crane_len(const List<T1> xs) {
  if (std::holds_alternative<typename List<T1>::Nil>(xs.v())) {
    return 0;
  }
  const auto &[_, r] = std::get<typename List<T1>::Cons>(xs.v());
  return sized_pair_crane_len<T1>(*r) + 1;
}

inline uint64_t sized_pair::size(std::pair<List<uint64_t>, List<bool>> p) {
  return sized_pair_crane_len(std::move(p.first)) +
         sized_pair_crane_len(std::move(p.second));
}

struct WrapperInstanceLiftedHelper {
  static inline const uint64_t use = sized_pair::size(std::make_pair(
      List<uint64_t>::cons(1, List<uint64_t>::cons(2, List<uint64_t>::nil())),
      List<bool>::cons(true, List<bool>::nil()))) +
                                     Sizes::twice(1);
};
