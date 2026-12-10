#pragma once
/// @file
/// In-place quicksort on an ST array (Lomuto partition), next to the pure
/// `quicksort_fun`. `STQuicksortProofs` shows that the two agree.

#include "crane_fn.h"
#include "saturating.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <numeric>
#include <optional>
#include <ranges>
#include <span>
#include <string>
#include <string_view>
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

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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

  /// `filter`.
  template <typename F> List<A> filter(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[x, l0] = *c;
      if (f(x)) {
        auto _cell = Cons(x, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Cons>(_node.v_mut()).l;
      }
      cur = l0.get();
    }
    auto _value = List<A>::nil();
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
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

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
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

/// The Lomuto scan of `arr[i..hi-1]` against the pivot value @p pv: an element
/// `<= pv` is swapped to @p s, the next free slot of the small region
/// `lo..s-1`. Returns the final @p s, with its bounds. It recurses on the
/// accessibility of `hi - i`, which is erased; the proofs are left as holes and
/// closed below the definition.
uint64_t lomuto_scan(std::span<uint64_t> arr, uint64_t pv, uint64_t lo,
                     uint64_t hi, uint64_t i, uint64_t s);
/// Lomuto partition of `arr[lo..hi]` around `arr[pividx]`; returns the final
/// position of the pivot, within `lo..hi`.
uint64_t partition(std::span<uint64_t> arr, uint64_t lo, uint64_t hi,
                   uint64_t pividx);
/// In-place quicksort of `arr[lo..hi]`. The pivot comes out of an effectful
/// `partition`, so the recursion is not structural: it is on the accessibility
/// of `hi - lo`, which `partition`'s bounds decrease. The proofs are erased; no
/// counter runs.
void quicksort_ST(std::span<uint64_t> arr, uint64_t lo, uint64_t hi);

struct STQuicksort {
  /// `quicksort_fun`, unfolded so it extracts here.
  static List<uint64_t> quicksort_fun(const List<uint64_t> &x);
  /// `quicksort_ST_list` at the C++ references.
  static List<uint64_t> quicksort_ST_mine(const List<uint64_t> &xs);
  /// `List.nth` on `nat`, extracted for the C++ test driver.
  static uint64_t nth(uint64_t n, const List<uint64_t> &l, uint64_t default_);
  /// The elements of @p l, each followed by `", "`.
  static std::string list_to_string_helper(const List<uint64_t> &l);
  /// @p l printed between brackets, for comparing the two sorts.
  static std::string list_to_string(const List<uint64_t> &l);
  /// An unsorted input shared by both sorts.
  [[gnu::used]] static inline const List<uint64_t> input_lst1 =
      List<uint64_t>::of(
          {212498, 127, 5981, 2749812, 74879, 126, 4, 51, 2412, 10645});
  /// `STQuicksort::input_lst1` sorted in place, printed; benchmarked against
  /// the pure sort.
  static std::string test_quicksort_ST();
  /// `STQuicksort::input_lst1` sorted by `STQuicksort::quicksort_fun`, printed.
  static std::string test_quicksort_fun();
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
