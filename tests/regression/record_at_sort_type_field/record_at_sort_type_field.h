#pragma once
/// @file
/// Crane bug: a value of a record or inductive instantiated at a sort, whose
/// fields hold types -- `{| unwrap := nat |} : wrap Set`,
/// `{| pfst := nat; psnd := bool |} : pair Set Set` -- is built from thunks
/// that throw. A type in a value position is emitted as
/// `([]() -> crane::obj { throw std::logic_error("unreachable"); })()` rather
/// than as a placeholder, and the constants are initialised at program start,
/// so the program aborts before `main` even though nothing reads them. OCaml
/// extraction writes `__` there.

#include "crane_fn.h"
#include <cstdint>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct RecordAtSortTypeField {
  template <typename A> struct wrap {
    A unwrap;

    // ACCESSORS
    template <typename U>
      requires crane_convertible<U, const A &>
    operator wrap<U>() const {
      return {[&]() -> U {
        if constexpr (crane_convertible<U, const A &>) {
          return crane_convert<U>(unwrap);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }
  };

  static inline const wrap<crane::obj> w = wrap<crane::obj>{crane::obj()};

  template <typename A, typename B> struct pair {
    A pfst;
    B psnd;

    // ACCESSORS
    template <typename U0, typename U1>
      requires crane_convertible<U0, const A &> &&
               crane_convertible<U1, const B &>
    operator pair<U0, U1>() const {
      return {[&]() -> U0 {
                if constexpr (crane_convertible<U0, const A &>) {
                  return crane_convert<U0>(pfst);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              [&]() -> U1 {
                if constexpr (crane_convertible<U1, const B &>) {
                  return crane_convert<U1>(psnd);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
    }
  };

  static inline const pair<crane::obj, crane::obj> tp =
      pair<crane::obj, crane::obj>{crane::obj(), crane::obj()};

  template <typename A, typename B> struct pr {
    // DATA
    A a0;
    B a1;

    // ACCESSORS
    pr<A, B> clone() const { return {a0, a1}; }

    template <typename U0, typename U1>
      requires crane_convertible<U0, const A &> &&
               crane_convertible<U1, const B &>
    operator pr<U0, U1>() const {
      return {[&]() -> U0 {
                if constexpr (crane_convertible<U0, const A &>) {
                  return crane_convert<U0>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              [&]() -> U1 {
                if constexpr (crane_convertible<U1, const B &>) {
                  return crane_convert<U1>(a1);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
    }

    // CREATORS
    static pr<A, B> p(A a0, B a1) { return {std::move(a0), std::move(a1)}; }
  };

  template <typename A, typename B, typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const A &, const B &>
  static P pr_rect(F &&p0, const pr<A, B> &p1) {
    const auto &[a, b] = p1;
    return p0(a, b);
  }

  template <typename A, typename B, typename P, typename F>
  static P pr_rec(F &&p0, const pr<A, B> &p1) {
    return pr_rect<A, B, P>(p0, p1);
  }

  static inline const pr<crane::obj, uint64_t> p =
      pr<crane::obj, uint64_t>::p(crane::obj(), 3);
  static inline const uint64_t result = []() {
    const auto &_sv = p;
    const auto &[_, n] = _sv;
    return n;
  }();
};
