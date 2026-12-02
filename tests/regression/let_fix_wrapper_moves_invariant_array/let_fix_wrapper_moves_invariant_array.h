#pragma once
/// @file
/// A `let fix` over an array it passes unchanged, called twice, the array used
/// again after (Ephyra round 35, FZ_ST + FZ_ARRAYS, seeds 3503 and 3504;
/// pre-existing, also at a27060583; not minimised). `h1` is not loopified (its
/// closure reads `q4`); its wrapper, which supplies the invariant array, is
/// `h1_impl(h1_impl, k2, acc3, std::move(a0))`, so the second call passes a
/// moved-from `std::shared_ptr` and dereferences null: UBSan "reference binding
/// to null pointer of type 'std::vector\<unsigned long long\>'", a crash
/// without it. Fixed with `st_ref_param_moved_while_lent`: `Local_closures` no
/// longer replaces a parameter the wrapper moves from by the variable its calls
/// pass.

#include "crane_fn.h"
#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <span>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

template <typename A> struct List;

struct ListDef {
  /// seq computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
};

struct ST {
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
  template <typename A, typename B, typename F2>
  static B for_each_with(const List<A> &xs, const B &v, F2 &&f);
};

struct LetFixWrapperMovesInvariantArray {
  enum class Wit { MKWIT };
  static uint64_t obs_t(uint64_t v);
  static uint64_t obs_list(const List<uint64_t> &l);
  static std::shared_ptr<std::vector<uint64_t>> mk_arr(uint64_t v);
  static std::shared_ptr<std::vector<uint64_t>>
  pick_arr(bool b, std::shared_ptr<std::vector<uint64_t>> x,
           std::shared_ptr<std::vector<uint64_t>> y);
  static std::shared_ptr<std::vector<uint64_t>> mk_empty();
  static std::shared_ptr<std::vector<uint64_t>>
  mk_of_list(const List<uint64_t> &xs);
  static uint64_t st_1();
  static inline const uint64_t t_1 = st_1();
};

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

template <typename A, typename B, typename F2>
B ST::for_each_with(const List<A> &xs, const B &v, F2 &&f) {
  if (std::holds_alternative<typename List<A>::Nil>(xs.v())) {
    return v;
  } else {
    const auto &[h, t] = std::get<typename List<A>::Cons>(xs.v());
    return for_each_with<A, B>(*t, f(v, h), f);
  }
}
