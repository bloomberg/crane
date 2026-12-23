#pragma once
/// @file

#include "crane_fn.h"
#include <cstdint>
#include <utility>
#include <variant>

/// Memory safety probe: type-indexed inductives and erased fields.
///
/// When an inductive is indexed by a type (not parameterized), Crane erases the
/// index to std::any. Accessing fields stored as std::any requires any_cast,
/// which creates a temporary. If a reference to the any_cast result is used
/// after the temporary dies, we get UB.
///
/// This probes patterns where:
/// 1. A type-indexed container stores values as std::any
/// 2. Pattern matching extracts the any value
/// 3. The extracted value is used in a context where its lifetime may have
/// ended
struct ErasedFieldDangle {
  /// A container indexed by the element type — not parameterized. The index is
  /// erased to std::any in C++.
  struct box {
    // DATA
    crane::obj a0;

    // ACCESSORS
    box clone() const { return {a0}; }

    // CREATORS
    static box mkbox(crane::obj a0) { return {std::move(a0)}; }

    /// Extract the value from a box. In Rocq this is safe. In C++, the any_cast
    /// result is a temporary.
    template <typename A> A unbox() const {
      const auto &[x] = *this;
      return crane_any_cast<A>(x);
    }

    template <typename P, typename S, typename F> P box_rec(F &&mkBox) const {
      return this->template box_rect<P, S>(mkBox);
    }

    template <typename P, typename S, typename F> P box_rect(F &&mkBox) const {
      const auto &[a] = *this;
      return crane_any_cast<P>(crane_call_erased(mkBox, crane_any_cast<S>(a)));
    }
  };

  /// Nested boxes: box of box.
  static inline const box nested_box =
      box::mkbox(std::make_pair(UINT64_C(42), UINT64_C(58)));
  static inline const uint64_t test_unbox_nested = []() {
    std::pair<uint64_t, uint64_t> p =
        nested_box.template unbox<std::pair<uint64_t, uint64_t>>();
    return p.first + p.second;
  }();
  /// Use unboxed value in a computation.
  static inline const uint64_t test_unbox_compute = []() {
    uint64_t x = box::mkbox(UINT64_C(10)).template unbox<uint64_t>();
    uint64_t y = box::mkbox(UINT64_C(20)).template unbox<uint64_t>();
    return x + y;
  }();
  /// Chain unbox through multiple let bindings.
  static inline const uint64_t test_chain_unbox = []() {
    box b1 = box::mkbox(UINT64_C(5));
    box b2 =
        box::mkbox(crane::any_cast<uint64_t>(b1.template unbox<uint64_t>()) +
                   UINT64_C(10));
    box b3 =
        box::mkbox(crane::any_cast<uint64_t>(b2.template unbox<uint64_t>()) +
                   UINT64_C(20));
    return b3.template unbox<uint64_t>();
  }();
  /// Pass unboxed value to a higher-order function.
  static inline const uint64_t test_hof_unbox = []() {
    box b = box::mkbox(
        crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x * 2; }));
    return b.template unbox<crane::fn<uint64_t(uint64_t)>>()(UINT64_C(21));
  }();

  /// Existential container: hide the type.
  struct exists_box {
    // DATA
    crane::obj a0;
    crane::fn<uint64_t(crane::obj)> a1;

    // ACCESSORS
    exists_box clone() const { return {a0, a1}; }

    // CREATORS
    static exists_box pack(crane::obj a0, crane::fn<uint64_t(crane::obj)> a1) {
      return {std::move(a0), std::move(a1)};
    }

    uint64_t run_exists() const {
      const auto &[x, f] = *this;
      return f(x);
    }

    template <typename P, typename F> P exists_box_rec(F &&pack) const {
      return this->template exists_box_rect<P>(pack);
    }

    template <typename P, typename F> P exists_box_rect(F &&pack) const {
      const auto &[a, n] = *this;
      return crane_any_cast<P>(pack(a, n));
    }
  };

  static inline const uint64_t test_exists = []() {
    exists_box e = exists_box::pack(
        UINT64_C(7),
        crane::fn<uint64_t(crane::obj)>([](const crane::obj &x) -> uint64_t {
          return crane::any_cast<uint64_t>(x) * crane::any_cast<uint64_t>(x);
        }));
    return e.run_exists();
  }();
};
