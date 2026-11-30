#pragma once
/// @file
/// Found by Ephyra (round 22, ASan). Memory safety: a recursion over two
/// lists whose last case runs a local fixpoint that calls the function
/// again, under `Set Crane Loopify` and `Set Crane SharedVariant`.
/// Expected `result = 6`, with no memory error (the test is built with
/// ASan, as the dune rule says).
///
/// Fixed: Loopify's `_call` frame held `l` and `m` by pointer, and the
/// adopted `go` entry pushed `_call{crane_raw(a10), crane_raw(a1)}` from
/// the `crane::shared_box` copies its own frame kept, which died with the
/// handler. The plan took every pointer field for a cell a copy of the
/// field shares, but a shared variant holds the value in the slot itself,
/// so a frame's copy of it is a value of its own. Now only fields whose
/// value lies in a cell count as such (in the frame storage plan and in
/// the parts a turn passes), and the frame holds `l` and `m` by value.

#include "crane_fn.h"
#include "crane_variant.h"
#include "obj.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <stdexcept>
#include <utility>

template <typename A, typename B> struct Sum;
template <typename A> struct List;

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`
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

  template <typename CraneU0, typename CraneU1>
  Sum(const Sum<CraneU0, CraneU1> &_other)
      : v_([&]() -> variant_t {
          if (crane::holds_alternative<typename Sum<CraneU0, CraneU1>::Inl>(
                  _other.v())) {
            const auto &[a0] =
                crane::get<typename Sum<CraneU0, CraneU1>::Inl>(_other.v());
            return Inl{[&]() -> A {
              if constexpr (crane_convertible<A, const CraneU0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                crane::get<typename Sum<CraneU0, CraneU1>::Inr>(_other.v());
            return Inr{[&]() -> B {
              if constexpr (crane_convertible<B, const CraneU1 &>) {
                return crane_convert<B>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// Polymorphic lists and some operations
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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (crane::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                crane::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? crane::shared_box<List<A>>::make(
                         crane_convert<List<A>>(*l))
                   : nullptr)};
          }
        }()) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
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
      z4(List<Sum<bool, uint64_t>>::cons(
          Sum<bool, uint64_t>::inr(UINT64_C(0)),
          List<Sum<bool, uint64_t>>::cons(
              Sum<bool, uint64_t>::inr(UINT64_C(0)),
              List<Sum<bool, uint64_t>>::cons(Sum<bool, uint64_t>::inl(true),
                                              List<Sum<bool,
                                                       uint64_t>>::nil()))),
         List<std::pair<uint64_t, bool>>::cons(
             std::make_pair(UINT64_C(0), true),
             List<std::pair<uint64_t, bool>>::nil()));
};
