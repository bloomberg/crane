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
    template <typename CraneU> operator wrap<CraneU>() const {
      return {[&]() -> CraneU {
        if constexpr (crane_convertible<CraneU, const A &>) {
          return crane_convert<CraneU>(unwrap);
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
    template <typename CraneU0, typename CraneU1>
    operator pair<CraneU0, CraneU1>() const {
      return {[&]() -> CraneU0 {
                if constexpr (crane_convertible<CraneU0, const A &>) {
                  return crane_convert<CraneU0>(pfst);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              [&]() -> CraneU1 {
                if constexpr (crane_convertible<CraneU1, const B &>) {
                  return crane_convert<CraneU1>(psnd);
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

    template <typename CraneU0, typename CraneU1>
    operator pr<CraneU0, CraneU1>() const {
      return {[&]() -> CraneU0 {
                if constexpr (crane_convertible<CraneU0, const A &>) {
                  return crane_convert<CraneU0>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              [&]() -> CraneU1 {
                if constexpr (crane_convertible<CraneU1, const B &>) {
                  return crane_convert<CraneU1>(a1);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
    }

    // CREATORS
    static pr<A, B> p(A a0, B a1) { return {std::move(a0), std::move(a1)}; }
  };

  template <typename A, typename B, typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const A &, const B &>
  static P pr_rect(F0 &&f, const pr<A, B> &p0) {
    const auto &[a, b] = p0;
    return f(a, b);
  }

  template <typename A, typename B, typename P, typename F0>
  static P pr_rec(F0 &&f, const pr<A, B> &p0) {
    return pr_rect<A, B, P>(f, p0);
  }

  static inline const pr<crane::obj, uint64_t> p =
      pr<crane::obj, uint64_t>::p(crane::obj(), UINT64_C(3));
  static inline const uint64_t result = []() {
    const auto &_sv = p;
    const auto &[_, n] = _sv;
    return n;
  }();
};
