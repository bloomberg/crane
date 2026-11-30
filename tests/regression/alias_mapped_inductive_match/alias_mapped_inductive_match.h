#pragma once
/// @file
/// Crane bug: an inductive with a type mapping, reached
/// through a module alias, gets its mapped C++ type but not the rest of its
/// mapping.  The type mapping is keyed by the definition (canonical
/// identity), so <tt>N\.opt</tt> for `Module N := M` is
/// `std::optional<uint64_t>`;
/// the match template was keyed by the name it was registered under, so a
/// match on an <tt>N\.opt</tt> is generated as for an ordinary Crane variant --
/// <tt>std::holds_alternative\<\.\.\.::No\>(o\.v())</tt> on a `std::optional`:
/// "no type
/// named 'No'".

#include <cstdint>
#include <optional>
#include <utility>

struct AliasMappedInductiveMatch {
  struct M {
    template <typename T1, typename F1>
    static T1 opt_rect(T1 f, F1 &&f0, std::optional<uint64_t> o) {
      if (o.has_value()) {
        const uint64_t &n = *o;
        return f0(n);
      } else {
        return f;
      }
    }

    template <typename T1, typename F1>
    static T1 opt_rec(T1 f, F1 &&f0, std::optional<uint64_t> o) {
      return opt_rect<T1>(std::move(f), f0, o);
    }
  };

  using N = M;
  static uint64_t get(std::optional<uint64_t> o);
  static inline const uint64_t result =
      get(std::make_optional<uint64_t>(UINT64_C(4))) +
      get(std::optional<uint64_t>());
};
