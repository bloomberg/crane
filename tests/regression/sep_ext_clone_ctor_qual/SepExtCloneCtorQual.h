#pragma once
/// @file

#include <utility>
#include <variant>

#include "Datatypes.h"

namespace SepExtCloneCtorQual {
template <typename M>
concept OrderedType = requires {
  typename M::t;
};

template <OrderedType X> struct FMapList {
  /// The cons branch body is a value-capture lambda (fun _ =\> true). This
  /// triggers branch_needs_uptr_preextract for the list tail field, which was
  /// the code path that generated unqualified type names.
  template <typename T1>
  static bool has_tail(
      const typename Datatypes::template List<std::pair<typename X::t, T1>> &l,
      const T1 &) {
    if (std::holds_alternative<typename Datatypes::template List<
            std::pair<typename X::t, T1>>::Nil>(l.v())) {
      return false;
    } else {
      return true;
    }
  }
};
} // namespace SepExtCloneCtorQual
