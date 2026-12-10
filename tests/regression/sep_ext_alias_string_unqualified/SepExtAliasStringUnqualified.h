#pragma once
/// @file
/// Under Crane Separate Extraction, Stdlib's `string` reached through a type
/// alias in a submodule (`Definition t : Type := string`) was written as the
/// bare name `String` in a constructor's template argument:
/// `Datatypes::List<String>::cons(...)`, where `String` is the namespace of
/// `String_.h` and the type is `String::String`. The argument was the inductive
/// as lowered in its own module, spelled bare there, and its head was resolved
/// as a plain global's. A bare inductive written where it is not local is now
/// qualified as its namespaced spelling is: `Datatypes::List<String::String>`.
/// The alias sibling of `sep_ext_cross_file_string` (for module types). Found
/// by cranefuzz (round 46, FZ_SEP mode, seeds 46007/46008). Expected: compiles;
/// `r = 2`.

#include <cstdint>
#include <utility>
#include <variant>

#include "Ascii.h"
#include "Datatypes.h"
#include "String_.h"

namespace SepExtAliasStringUnqualified {
struct SepExtAliasStringUnqualified {
  template <typename A> static A hd_or(A d, const Datatypes::List<A> &l) {
    if (std::holds_alternative<typename Datatypes::List<A>::Nil>(l.v())) {
      return d;
    }
    const auto &[x, _] = std::get<typename Datatypes::List<A>::Cons>(l.v());
    return x;
  }

  struct M {
    using t = String::String;
    static t op(String::String v);
  };

  static const uint64_t &r() {
    static const uint64_t v =
        M::op(
            String::String::of({Ascii::Ascii::ascii0(false, false, false, true,
                                                     true, true, true, false),
                                Ascii::Ascii::ascii0(true, false, false, true,
                                                     true, true, true, false),
                                Ascii::Ascii::ascii0(false, true, false, true,
                                                     true, true, true,
                                                     false)}))
            .length();
    return v;
  }
};
} // namespace SepExtAliasStringUnqualified
