#pragma once
/// @file
/// Crane bug: two `Crane Extraction` targets in one file, the later depending
/// on the earlier, give a later header that does not compile even on its
/// own: it includes the earlier header and then defines the enclosing
/// struct, which that header already did -- "redefinition of
/// 'DependentExtractionTargets'".  The same for a submodule and its parent,
/// for sibling modules `A` and `B` with `B` using `A`, and for a section's
/// definition and then its module.  `regression/cross_unit_duplicate_symbol`
/// covers two files.

#include <cstdint>
#include <type_traits>
#include <variant>

struct DependentExtractionTargets {
  struct A {
    struct t {
      // DATA
      uint64_t a0;

      // ACCESSORS
      t clone() const { return {a0}; }

      // CREATORS
      static t t0(uint64_t a0) { return {a0}; }
    };

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const uint64_t &>
    static T1 t_rect(F0 &&f, const t &t0) {
      const auto &[a0] = t0;
      return f(a0);
    }

    template <typename T1, typename F0> static T1 t_rec(F0 &&f, const t &t0) {
      return t_rect<T1>(f, t0);
    }

    static uint64_t get(const t &x);
  };
};
