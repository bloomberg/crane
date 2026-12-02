#pragma once
/// @file
/// ST arrays: allocate an array (filled with a default or from a list), read,
/// swap and read back its elements. Proofs are in `STArraysProofs`.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <span>
#include <utility>
#include <variant>
#include <vector>

template <typename A> struct List;

struct STArrays {
  /// array_simp_fixed_init at the C++ references.
  static uint64_t array_simp_fixed_init();
  /// array_simp_list at the C++ references.
  static std::pair<std::pair<uint64_t, uint64_t>, List<uint64_t>>
  array_simp_list();
  /// swap_first_and_last_list at the C++ references.
  static List<uint64_t> swap_first_and_last_list(const List<uint64_t> &xs);
  /// `List.nth` on `nat`, extracted for the C++ test driver.
  static uint64_t nth(uint64_t n, const List<uint64_t> &l, uint64_t default_);
};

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

/// Reads cell `1` of six fives.
uint64_t array_simp_fixed_init();
/// The first element, the length and the elements of an array from a list.
std::pair<std::pair<uint64_t, uint64_t>, List<uint64_t>> array_simp_list();
/// @p xs with its first and last elements exchanged in place.
List<uint64_t> swap_first_and_last_list(const List<uint64_t> &xs);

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
