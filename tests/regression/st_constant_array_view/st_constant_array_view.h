#pragma once
/// @file
/// A constant whose initialiser holds an ST array a function returned
/// (pre-existing, found on branch no-crane-st). The constant is a
/// `static inline` member initialised by a lambda invoked in place; the array
/// in it is the canonical `std::shared_ptr<std::vector<A>>`, and every
/// operation taking a view of it (`read_array`, `array_length`,
/// `array_to_list`) is given the shared pointer itself: the pass that converts
/// a function body's arguments to the views their callees take only rewrote an
/// initialiser's string literals (clang: "type
/// 'std::shared_ptr\<std::vector\<uint64_t\>\>' does not provide a subscript
/// operator"). The bodies of the lambdas an initialiser holds now take views as
/// a function's body does.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <span>
#include <utility>
#include <variant>
#include <vector>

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

struct ST {
  /// The elements of @p arr below position @p i, in order, in front of @p acc:
  /// read from position `i - 1` down, each consed on, so the loop builds the
  /// list in place.
  template <typename A>
  static List<A> read_below(std::span<const A> arr, uint64_t i,
                            const List<A> &acc);
  /// A snapshot of the elements, in order; later writes do not change it.
  template <typename A> static List<A> array_to_list(std::span<const A> arr);
};

struct STConstantArrayView {
  /// A fresh array of @p n threes, returned.
  static std::shared_ptr<std::vector<uint64_t>> make(uint64_t n);
  /// Reads the array STConstantArrayView::make returns, at the top level.
  static inline const std::pair<std::pair<uint64_t, uint64_t>,
                                List<uint64_t>> c = []() {
    std::shared_ptr<std::vector<uint64_t>> a = make(2);
    (*a)[0] = UINT64_C(5);
    uint64_t x = (*a)[1];
    uint64_t n = static_cast<uint64_t>((*a).size());
    List<uint64_t> xs = ST::array_to_list<uint64_t>(*a);
    return std::make_pair(std::make_pair(x, n), std::move(xs));
  }();
};

template <typename A>
List<A> ST::read_below(std::span<const A> arr, uint64_t i, const List<A> &acc) {
  // Tail recursion as a loop.
  List<A> cur_acc = acc;
  while (i != 0) {
    uint64_t i_ = i - 1;
    cur_acc = List<A>::cons(arr[i_], std::move(cur_acc));
    i = i_;
  }
  return cur_acc;
}

template <typename A> List<A> ST::array_to_list(std::span<const A> arr) {
  uint64_t n = static_cast<uint64_t>(arr.size());
  return read_below<A>(arr, n, List<A>::nil());
}
