#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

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

/// `sumk` is tail recursive and loopifies into a loop that builds a chain of a
/// hundred thousand continuations. Each iteration must share the chain (a
/// `crane::fn` copy is a reference-count increment), not copy it: a by-value
/// `std::function` copied into the next capture once recursed a hundred
/// thousand deep and overflowed the stack. Destroying the chain is iterative
/// too.
///
/// Calling the chain, `k 0`, runs a hundred thousand closures, each
/// tail-calling the next (`fun s => k (x + s)`). C++ does not guarantee those
/// tail calls are eliminated: at `-O0` each level costs some 200 bytes of
/// stack, and about 40000 levels exhaust the default 8 MB stack. A deep
/// continuation chain needs an optimised build, so this test's dune rule
/// compiles it at `-O1` (docs/Reference-Manual.md, `Set Crane Loopify`).
struct CpsContinuationCopy {
  static uint64_t sumk(const List<uint64_t> &l,
                       const crane::fn<uint64_t(uint64_t)> &k);
  static inline const uint64_t run =
      sumk(ListDef::seq(0, 100000), [](uint64_t x) { return x; });
};
