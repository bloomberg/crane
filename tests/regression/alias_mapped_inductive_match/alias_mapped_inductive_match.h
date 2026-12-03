#pragma once
/// @file
/// Crane bug: an inductive with a type mapping, reached through a module alias,
/// gets its mapped C++ type but not the rest of its mapping. The type mapping
/// is keyed by the definition (canonical identity), so `N.opt` for
/// `Module N := M` is `std::optional<uint64_t>`; the match template was keyed
/// by the name it was registered under, so a match on an `N.opt` is generated
/// as for an ordinary Crane variant -- `std::holds_alternative<...::No>(o.v())`
/// on a `std::optional`: "no type named 'No'".

#include <cstdint>
#include <optional>
#include <utility>

struct AliasMappedInductiveMatch {
  struct M {
    template <typename P, typename F>
    static P opt_rect(P no, F &&yes, std::optional<uint64_t> o) {
      if (o.has_value()) {
        const uint64_t &n = *o;
        return yes(n);
      }
      return no;
    }

    template <typename P, typename F>
    static P opt_rec(P no, F &&yes, std::optional<uint64_t> o) {
      return opt_rect<P>(std::move(no), yes, o);
    }
  };

  using N = M;
  static uint64_t get(std::optional<uint64_t> o);
  static inline const uint64_t result =
      get(std::make_optional<uint64_t>(UINT64_C(4))) +
      get(std::optional<uint64_t>());
};
