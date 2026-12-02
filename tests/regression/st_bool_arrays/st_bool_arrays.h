#pragma once
/// @file
/// Arrays of `bool` beside arrays of `nat`, in one unit: two typed mappings of
/// `ST.array`. `ST.bool_array_mapping`, more specific than `ST.array_mapping`,
/// makes an array of `bool`s a `std::shared_ptr<std::valarray<bool>>` (a local
/// `std::valarray<bool>`), whose elements a `std::span<bool>` views, where a
/// `std::vector<bool>`'s packed bits could not be; an array of `nat`s stays a
/// `std::vector`. Every function takes spans: a loop over two arrays it swaps
/// (of each element type), a closure writing through one, an alias, an array
/// that escapes, and `first`, generic in the element type.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <span>
#include <utility>
#include <valarray>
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
  /// Left fold of a monadic step over a list, threading an accumulator: the
  /// shape of an imperative `for` loop. Written as a `Fixpoint` because the
  /// equivalent `foldM` does not extract well.
  template <typename A, typename B, typename F2>
  static B for_each_with(const List<A> &xs, const B &v, F2 &&f);
};

struct STBoolArrays {
  /// Counts the `true` cells among @p n from @p i: reads through
  /// `std::span<const bool>`.
  static uint64_t count_true(std::span<const bool> arr, uint64_t i, uint64_t n);
  /// Sets @p n cells from @p i: a tail-recursive write loop through
  /// `std::span<bool>`.
  static void set_from(std::span<bool> arr, uint64_t i, uint64_t n);
  /// Marks cell @p n of @p a, then cell `n - 1` of @p b, then of @p a ... down
  /// to `0`: a loop swapping its two arrays at every turn, so a loop variable
  /// holding a view would be rebound.
  static void ping_pong(std::span<bool> a, std::span<bool> b, uint64_t n);
  /// STBoolArrays::ping_pong over arrays of `nat`s, viewed by `std::span`.
  static void ping_pong_nat(std::span<uint64_t> a, std::span<uint64_t> b,
                            uint64_t n);
  /// Marks each cell @p xs names, through a closure.
  static void mark_all(std::shared_ptr<std::valarray<bool>> arr,
                       const List<uint64_t> &xs);
  /// Writes through an alias of its array.
  static void through_alias(std::span<bool> arr);

  /// The first cell, generic in the element type.
  template <typename A> static A first(std::span<const A> arr) {
    return arr[0];
  }

  /// Flips cell @p i and returns the array, which escapes: it stays shared.
  static std::shared_ptr<std::valarray<bool>>
  flip_keep(const std::shared_ptr<std::valarray<bool>> &arr, uint64_t i);
  /// Drives every shape over two arrays of @p n cells.
  static std::pair<std::pair<List<bool>, List<bool>>, uint64_t>
  bools(uint64_t n);
  /// STBoolArrays::first at `nat`, and STBoolArrays::ping_pong_nat.
  static std::pair<std::pair<uint64_t, List<uint64_t>>, List<uint64_t>>
  nats(uint64_t n);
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

template <typename A, typename B, typename F2>
B ST::for_each_with(const List<A> &xs, const B &v, F2 &&f) {
  // Tail recursion as a loop.
  B cur_v = v;
  const List<A> *cur_xs = &xs;
  while (true) {
    if (std::holds_alternative<typename List<A>::Nil>(cur_xs->v())) {
      return cur_v;
    } else {
      const auto &[h, t] = std::get<typename List<A>::Cons>(cur_xs->v());
      cur_v = f(cur_v, h);
      cur_xs = t.get();
    }
  }
}
