#pragma once
/// @file
/// Where an ST array lives. One used only through its views where it is created
/// is a local `std::vector` (`LocalStorage`), passed to a callee taking a span
/// as it is; one that escapes -- returned, aliased, captured by a closure that
/// may outlive the statement, stored in another array -- stays a
/// `std::shared_ptr<std::vector>`, every owner seeing the same elements.

#include "crane_fn.h"
#include "saturating.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <span>
#include <stdexcept>
#include <utility>
#include <variant>
#include <vector>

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

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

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
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, xs_] = *c;
      cur = xs_.get();
      ++n;
    }
    return n;
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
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
  /// Left fold of a monadic step over a list, threading an accumulator: the
  /// shape of an imperative `for` loop. Written as a `Fixpoint` because the
  /// equivalent `foldM` does not extract well.
  template <typename A, typename B, typename F>
  static B for_each_with(const List<A> &xs, const B &v, F &&f);
};

struct STArrayLocals {
  /// Writes `i * i` into @p n cells from @p i.
  static void squares_from(std::span<uint64_t> arr, uint64_t i, uint64_t n);
  /// Sums @p n cells from @p i.
  static uint64_t sum_from(std::span<const uint64_t> arr, uint64_t i,
                           uint64_t n);
  /// A local: created, written and read through views only.
  static uint64_t sum_squares(uint64_t n);
  /// A local built from a list.
  static std::pair<uint64_t, List<uint64_t>>
  reversed_sum(const List<uint64_t> &xs);
  /// Returns the array it creates: it escapes, so it is shared.
  static std::shared_ptr<std::vector<uint64_t>> make_filled(uint64_t n,
                                                            uint64_t v);
  /// Writes through the array `STArrayLocals::make_filled` returned, and swaps
  /// two of its cells: an operation indexing the vector the handle owns.
  static List<uint64_t> escaped(uint64_t n);
  /// Writes through an alias, then reads the original: one array.
  static uint64_t aliased(uint64_t n);
  /// Marks the cells @p xs names through a closure, then sums.
  static uint64_t captured(uint64_t n, const List<uint64_t> &xs);
  /// A store holding `nat`s at code `0` and arrays of `nat`s elsewhere.
  using NestV = crane::obj;
  /// An array of two arrays: the inner ones are stored, so shared; the outer
  /// one is a local. A write through the inner array read back from the outer
  /// one is seen through the other read.
  static std::pair<uint64_t, uint64_t> nested(uint64_t n);
};

template <typename A>
List<A> ST::read_below(std::span<const A> arr, uint64_t i, const List<A> &acc) {
  List<A> cur_acc = acc;
  while (i != 0) {
    --i;
    cur_acc = List<A>::cons(arr[i], std::move(cur_acc));
  }
  return cur_acc;
}

template <typename A> List<A> ST::array_to_list(std::span<const A> arr) {
  uint64_t n = static_cast<uint64_t>(arr.size());
  return read_below<A>(arr, n, List<A>::nil());
}

template <typename A>
void ST::write_from(std::span<A> arr, uint64_t i, const List<A> &xs) {
  const List<A> *cur_xs = &xs;
  while (const auto *c = std::get_if<typename List<A>::Cons>(&cur_xs->v())) {
    const auto &[x, xs_] = *c;
    arr[i] = x;
    cur_xs = xs_.get();
    ++i;
  }
}

template <typename A>
std::shared_ptr<std::vector<A>> ST::array_of_list(const List<A> &elems) {
  if (std::holds_alternative<typename List<A>::Nil>(elems.v())) {
    return std::make_shared<std::vector<A>>();
  }
  const auto &[x, xs] = std::get<typename List<A>::Cons>(elems.v());
  std::shared_ptr<std::vector<A>> arr =
      std::make_shared<std::vector<A>>(xs->length_onto(1), x);
  write_from<A>(*arr, 1, *xs);
  return arr;
}

template <typename A, typename B, typename F>
B ST::for_each_with(const List<A> &xs, const B &v, F &&f) {
  B cur_v = v;
  const List<A> *cur_xs = &xs;
  while (const auto *c = std::get_if<typename List<A>::Cons>(&cur_xs->v())) {
    const auto &[h, t] = *c;
    cur_v = f(cur_v, h);
    cur_xs = t.get();
  }
  return cur_v;
}
