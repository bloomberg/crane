#pragma once
/// @file
/// Helper functions taking an ST array. An array is a
/// `std::shared_ptr<std::vector<A>>`, a mutable handle with a read view
/// `std::span<const A>` and a writable view `std::span<A>`, so each helper
/// below is a function of its own:
///
/// - `peek` only reads a cell: `std::span<const T>`.
/// - `bump` reads one cell and writes it back: `std::span<T>` (Read + Write
/// joins to the writable view, which narrows to the read view for the read).
/// - `ST.swap_array` (from `ST`, not unfolded) likewise.
/// - `outer -> middle -> ST.write_array`: the write reaches `outer` through
/// `middle`; both take `std::span<T>`.
/// - `write_and_refill` writes a cell and calls `refill`, a test-only operation
/// that writes the whole array canonically (`WriteCanonical`): Write +
/// WriteCanonical gives the canonical write-through form,
/// `const std::shared_ptr<...>&`.
/// - `pick` returns one of its arrays, so it takes them by value, and so does
/// `write_then_pick`, which writes one and passes both to `pick` (`keep`, which
/// returns its array through `Ret`, stays `const&`: see there); `regrow` (a
/// test-only operation that reseats the handle, `Replace`) makes
/// `regrow_then_write` take `std::shared_ptr<...>&`.
/// - Arrays of `nat` and of `bool`: an array of `bool`s is a
/// `std::valarray<bool>` (the more specific `ST.bool_array_mapping`), whose
/// elements a span views, so `flip` takes a `std::span<bool>`.

#include "crane_fn.h"
#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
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

  /// @p n plus the length of `xs`.
  uint64_t length_onto(uint64_t n) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return n;
      } else {
        const auto &[_, xs_] = std::get<typename List<A>::Cons>(_sv.v());
        cur = xs_.get();
        ++n;
      }
    }
  }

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

struct ST {
  /// The elements of @p arr below position @p i, in order, in front of @p acc:
  /// read from position `i - 1` down, each consed on, so the loop builds the
  /// list in place.
  template <typename A>
  static List<A> read_below(std::span<const A> arr, uint64_t i,
                            const List<A> &acc);
  /// A snapshot of the elements, in order; later writes do not change it.
  template <typename A> static List<A> array_to_list(std::span<const A> arr);
  /// Write @p xs into @p arr from position @p i on.
  template <typename A>
  static void write_from(std::span<A> arr, uint64_t i, const List<A> &xs);
  /// A fresh array holding @p elems, in order: filled with the first element,
  /// the others then written over it.
  template <typename A>
  static std::shared_ptr<std::vector<A>> array_of_list(const List<A> &elems);
};

struct STArrayHelpers {
  /// Only reads a cell.
  static uint64_t peek(std::span<const uint64_t> arr, uint64_t i);
  /// Reads one cell and writes it back.
  static void bump(std::span<uint64_t> arr, uint64_t i);
  /// A write two calls deep.
  static void middle(std::span<uint64_t> arr, uint64_t i);
  /// Writes only through STArrayHelpers::middle, so still takes the writable
  /// view.
  static void outer(std::span<uint64_t> arr);
  /// Swaps the first and last cells: `ST.swap_array` is called, not unfolded.
  static void swap_ends(std::span<uint64_t> arr, uint64_t last);
  /// Returns one of its arrays: it keeps them, so takes them by value.
  static std::shared_ptr<std::vector<uint64_t>>
  pick(bool b, std::shared_ptr<std::vector<uint64_t>> arr1,
       std::shared_ptr<std::vector<uint64_t>> arr2);
  /// Writes its first array and passes both to STArrayHelpers::pick, which
  /// keeps them: by value too.
  static std::shared_ptr<std::vector<uint64_t>>
  write_then_pick(std::shared_ptr<std::vector<uint64_t>> arr1,
                  std::shared_ptr<std::vector<uint64_t>> arr2);
  /// Returns its array through the monad's `Ret`, a legacy mapping whose
  /// argument Crane takes to be only read: borrowed, and copied where it is
  /// returned.
  static std::shared_ptr<std::vector<uint64_t>>
  keep(const std::shared_ptr<std::vector<uint64_t>> &arr);
  /// Zeroes @p n cells from @p i: a tail-recursive write loop keeps the
  /// writable view.
  static void zero_from(std::span<uint64_t> arr, uint64_t i, uint64_t n);
  /// Sums @p n cells from @p i: a non-tail-recursive read keeps the read view.
  static uint64_t sum_from(std::span<const uint64_t> arr, uint64_t i,
                           uint64_t n);
  /// Writes a cell, then refills the array canonically.
  static void
  write_and_refill(const std::shared_ptr<std::vector<uint64_t>> &arr,
                   uint64_t v);
  /// Replaces its array, then writes the new one.
  static void regrow_then_write(std::shared_ptr<std::vector<uint64_t>> &arr,
                                uint64_t n);
  /// A `bool` array: reads one cell and writes its negation back.
  static void flip(std::span<bool> arr, uint64_t i);
  /// Drives STArrayHelpers::bump, STArrayHelpers::outer and
  /// STArrayHelpers::swap_ends over an array made from @p xs.
  static List<uint64_t> helpers_list(const List<uint64_t> &xs);
  /// Writes through the array STArrayHelpers::keep and
  /// STArrayHelpers::write_then_pick return, then reads the originals.
  static std::pair<List<uint64_t>, List<uint64_t>> keep_list(uint64_t n);
  /// Drives STArrayHelpers::write_and_refill, then reads the array back.
  static std::pair<uint64_t, List<uint64_t>> refill_list(uint64_t n);
  /// Drives the recursive helpers STArrayHelpers::zero_from and
  /// STArrayHelpers::sum_from.
  static std::pair<uint64_t, List<uint64_t>> loops_list(uint64_t n);
  /// Checks that the caller sees the array STArrayHelpers::regrow_then_write
  /// reseated.
  static List<uint64_t> regrow_list(uint64_t n);
  /// Flips cells `0` and `2` of a `bool` array made from @p bs.
  static List<bool> flip_list(const List<bool> &bs);
  /// Flips cell `1` of a `bool` array filled with `false`.
  static std::pair<bool, List<bool>> bools_filled(uint64_t n);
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

template <typename A>
void ST::write_from(std::span<A> arr, uint64_t i, const List<A> &xs) {
  // Tail recursion as a loop.
  const List<A> *cur_xs = &xs;
  while (true) {
    if (std::holds_alternative<typename List<A>::Nil>(cur_xs->v())) {
      return;
    } else {
      const auto &[x, xs_] = std::get<typename List<A>::Cons>(cur_xs->v());
      arr[i] = x;
      cur_xs = xs_.get();
      ++i;
    }
  }
}

template <typename A>
std::shared_ptr<std::vector<A>> ST::array_of_list(const List<A> &elems) {
  if (std::holds_alternative<typename List<A>::Nil>(elems.v())) {
    return std::make_shared<std::vector<A>>();
  } else {
    const auto &[x, xs] = std::get<typename List<A>::Cons>(elems.v());
    std::shared_ptr<std::vector<A>> arr = std::make_shared<std::vector<A>>(
        static_cast<std::size_t>(xs->length_onto(UINT64_C(1))), x);
    write_from<A>(*arr, 1, *xs);
    return arr;
  }
}
