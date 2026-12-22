#pragma once
/// @file
/// The forms ST code is written in, each as it should read in C++:
/// - `pair_parts`: a pair read from a reference and from an array, taken apart
/// where it is read (`auto [a, _] = r;`), one part unused;
/// - `fib_step`: a parallel update through reads, `a, b := b, a + b`: one
/// temporary, the reads of the other used as they are;
/// - `sum_with`: a function over an array passed partially applied to
/// `ST.for_each_with`, which takes the array by its view;
/// - `count_back`: a recursion that is no tail call, whose result the explicit
/// stack hands back without a move;
/// - `unused_param`: a function that ignores its reference, called with the
/// view its caller holds: the parameter is the read view.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

template <typename A> struct List;

struct ListDef {
  /// `seq` computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
};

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

struct ST {
  /// Left fold of a monadic step over a list, threading an accumulator: the
  /// shape of an imperative `for` loop. Written as a `Fixpoint` because the
  /// equivalent `foldM` does not extract well.
  template <typename A, typename B, typename F>
    requires std::is_invocable_r_v<B, F &, B &, const A &>
  static B for_each_with(const List<A> &xs, const B &v, F &&f);
};

/// One part of a pair from a reference plus one from an array.
uint64_t pair_parts();
/// The @p nth Fibonacci number by @p n parallel updates of two references.
uint64_t fib_step(uint64_t n);
/// One step of `sum_with`: add element @p i to @p acc.
uint64_t add_at(std::span<const uint64_t> arr, uint64_t acc, uint64_t i);
/// Sums an array by `ST.for_each_with` over its indices: `3 + 3 + 10 + 3`.
uint64_t sum_with();
/// Recurses first, then stores the result at `k' mod 4` and adds @p k.
uint64_t count_back(std::span<uint64_t> arr, uint64_t k);
/// `count_back` over a fresh four-element array.
uint64_t run_count_back();
/// Ignores its reference.
uint64_t ignore_ref(const uint64_t *_x0, uint64_t n);
/// Writes `r`, then hands it to `ignore_ref`.
uint64_t pass_view(uint64_t *r0);
/// `pass_view` on a fresh reference.
uint64_t unused_param();

struct STReadableForms {
  /// `pair_parts`, run in C++.
  static inline const uint64_t pair_parts = ::pair_parts();
  /// `fib_step`, run in C++.
  static uint64_t fib_step(uint64_t n);
  /// `sum_with`, run in C++.
  static inline const uint64_t sum_with = ::sum_with();
  /// `run_count_back`, run in C++.
  static inline const uint64_t count_back = run_count_back();
  /// `unused_param`, run in C++.
  static inline const uint64_t unused_param = ::unused_param();
};

template <typename A, typename B, typename F>
  requires std::is_invocable_r_v<B, F &, B &, const A &>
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
