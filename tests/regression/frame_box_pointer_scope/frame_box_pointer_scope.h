#pragma once
/// @file
/// Found by Ephyra (round 22, ASan). Memory safety: a recursion over two lists
/// whose last case runs a local fixpoint that calls the function again, under
/// `Set Crane Loopify` and `Set Crane SharedVariant`. Expected `result = 6`,
/// with no memory error (the test is built with ASan, as the dune rule says).
///
/// Fixed: Loopify's `_call` frame held `l` and `m` by pointer, and the adopted
/// `go` entry pushed `_call{crane_raw(a10), crane_raw(a1)}` from the
/// `crane::shared_box` copies its own frame kept, which died with the handler.
/// The plan took every pointer field for a cell a copy of the field shares, but
/// a shared variant holds the value in the slot itself, so a frame's copy of it
/// is a value of its own. Now only fields whose value lies in a cell count as
/// such (in the frame storage plan and in the parts a turn passes), and the
/// frame holds `l` and `m` by value.

#include "crane_variant.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstdint>
#include <initializer_list>
#include <ranges>
#include <utility>

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = crane::shared_variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    crane::shared_box<List<A>> l;
  };

  using variant_t = crane::shared_variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct FrameBoxPointerScope {
  static uint64_t z4(const List<Sum<bool, uint64_t>> &l,
                     const List<std::pair<uint64_t, bool>> &m);
  static inline const uint64_t result =
      z4(List<Sum<bool, uint64_t>>::of(
          {Sum<bool, uint64_t>::inr(0), Sum<bool, uint64_t>::inr(0),
           Sum<bool, uint64_t>::inl(true)}),
         List<std::pair<uint64_t, bool>>::cons(
             std::make_pair(UINT64_C(0), true),
             List<std::pair<uint64_t, bool>>::nil()));
};
