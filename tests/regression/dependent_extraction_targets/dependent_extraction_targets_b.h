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

    static uint64_t get(const t &x);
  };

  struct B {
    static inline const uint64_t use = A::get(A::t::t0(UINT64_C(9)));
  };
};
