#pragma once
/// @file
/// <tt>ST\.array_of_list</tt> under `Set Crane SharedVariant` (Ephyra round 34,
/// FZ_ST + FZ_ARRAYS).  The list is a generated `List`, whose alternatives
/// live in a `crane::shared_variant` under SharedVariant; crane_st.h's
/// `vector_of_list` walked it with `std::get_if`, which only takes a
/// `std::variant`: clang's "no matching function for call to 'get_if'"
/// (`new_list_array` did the same on main).  It now finds `get_if` by the
/// variant's namespace.

#include "crane_fn.h"
#include "crane_variant.h"
#include "obj.h"
#include "shared_variant.h"
#include <crane_st.h>
#include <cstdint>
#include <memory>
#include <span>
#include <stdexcept>
#include <utility>
#include <valarray>
#include <vector>

template <typename A> struct List;

struct STArrayOfListSharedVariant {
  /// The sum of an array made from @p xs, and its elements read back.
  static std::pair<uint64_t, List<uint64_t>> sum_of(const List<uint64_t> &xs);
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
