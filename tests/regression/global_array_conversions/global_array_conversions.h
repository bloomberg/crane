#pragma once
/// @file
/// `ST.array_length`, `ST.empty_array`, and `ST.array_of_list` and
/// `ST.array_to_list`, which are Rocq loops over the primitives, at `nat` (a
/// `std::vector`) and at `bool` (a `std::valarray<bool>`, which
/// `ST.bool_array_constructions` builds from the value first): on the empty
/// list and on longer ones, an array made from a list and returned, and an
/// empty array that escapes. The programs are written for `ST.run_global`.

#include "crane_fn.h"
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

struct Programs {
  /// The length of the array made from @p xs, and its elements.
  static std::pair<uint64_t, List<uint64_t>>
  nat_round_trip(const List<uint64_t> &xs);
  /// Programs::nat_round_trip for `bool`s.
  static std::pair<uint64_t, List<bool>> bool_round_trip(const List<bool> &bs);
  /// A fresh array holding @p bs, returned: the canonical
  /// `std::shared_ptr<std::valarray<bool>>`.
  static std::shared_ptr<std::valarray<bool>> bools_of(const List<bool> &bs);
  /// An empty array of `nat`s, returned.
  static std::shared_ptr<std::vector<uint64_t>> no_nats();
  /// The array Programs::bools_of returns, its last cell negated, read back.
  static List<bool> negate_last(const List<bool> &bs);
  /// The length and elements of the empty array Programs::no_nats returns.
  static std::pair<uint64_t, List<uint64_t>> empty_nats();
  /// The length and elements of a local empty array of `bool`s.
  static std::pair<uint64_t, List<bool>> empty_bools();
};

struct GlobalArrayConversions {
  /// Programs::nat_round_trip at the C++ references.
  static std::pair<uint64_t, List<uint64_t>>
  nat_round_trip(const List<uint64_t> &xs);
  /// Programs::bool_round_trip at the C++ references.
  static std::pair<uint64_t, List<bool>> bool_round_trip(const List<bool> &bs);
  /// Programs::bools_of at the C++ references.
  static std::shared_ptr<std::valarray<bool>> bools_of(const List<bool> &bs);
  /// Programs::no_nats at the C++ references.
  static std::shared_ptr<std::vector<uint64_t>> no_nats();
  /// Programs::negate_last at the C++ references.
  static List<bool> negate_last(const List<bool> &bs);
  /// Programs::empty_nats at the C++ references.
  static std::pair<uint64_t, List<uint64_t>> empty_nats();
  /// Programs::empty_bools at the C++ references.
  static std::pair<uint64_t, List<bool>> empty_bools();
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
