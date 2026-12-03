#pragma once
/// @file
/// Crane bug: two `Crane Extraction` targets in one file, the later depending
/// on the earlier, give a later header that does not compile even on its own:
/// it includes the earlier header and then defines the enclosing struct, which
/// that header already did -- "redefinition of 'DependentExtractionTargets'".
/// The same for a submodule and its parent, for sibling modules `A` and `B`
/// with `B` using `A`, and for a section's definition and then its module.
/// `regression/cross_unit_duplicate_symbol` covers two files.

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

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    static P t_rect(F &&t0, const t &t1) {
      const auto &[n] = t1;
      return t0(n);
    }

    template <typename P, typename F> static P t_rec(F &&t0, const t &t1) {
      return t_rect<P>(t0, t1);
    }

    static uint64_t get(const t &x);
  };
};
