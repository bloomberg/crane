#pragma once
/// @file
/// Every inductive's C++ struct declares members of its own — `v`, `v_`,
/// `v_mut`, `clone` and `variant_t`. A user name that lands beside them in that
/// struct must be renamed, but two spellings are not:
///
/// - a constructor field named `clone` becomes a data member `clone` beside the
/// generated `clone()`, which C++ rejects as a redefinition;
///
/// - an inductive named `clone` gives a struct `clone` whose generated
/// `clone()` then reads as a constructor with a return type.

#include <cstdint>
#include <type_traits>
#include <variant>

struct GeneratedMemberNameCollision {
  struct boxed {
    // DATA
    uint64_t clone_0;
    uint64_t v_mut_1;

    // ACCESSORS
    boxed clone() const { return {clone_0, v_mut_1}; }

    // CREATORS
    static boxed box(uint64_t clone_0, uint64_t v_mut_1) {
      return {clone_0, v_mut_1};
    }

    uint64_t unbox() const {
      const auto &[a, b0] = *this;
      return a + b0;
    }

    template <typename P, typename F0> P boxed_rec(F0 &&f) const {
      return this->template boxed_rect<P>(f);
    }

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &,
                                     const uint64_t &>
    P boxed_rect(F0 &&f) const {
      const auto &[clone, v_mut] = *this;
      return f(clone, v_mut);
    }
  };

  struct clone0 {
    // DATA
    uint64_t a0;

    // ACCESSORS
    clone0 clone() const { return {a0}; }

    // CREATORS
    static clone0 dup(uint64_t a0) { return {a0}; }

    uint64_t undup() const {
      const auto &[n] = *this;
      return n;
    }

    template <typename P, typename F0> P clone_rec(F0 &&f) const {
      return this->template clone_rect<P>(f);
    }

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P clone_rect(F0 &&f) const {
      const auto &[n] = *this;
      return f(n);
    }
  };

  static inline const uint64_t boxed_sum =
      boxed::box(UINT64_C(1), UINT64_C(2)).unbox();
  static inline const uint64_t clone_val = clone0::dup(UINT64_C(4)).undup();
};
