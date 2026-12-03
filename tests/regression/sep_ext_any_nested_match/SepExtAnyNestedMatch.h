#pragma once
/// @file
/// WIP: Pattern-matching on a nested tuple whose component types are erased
/// generates a double-cast: the inner any_cast uses the concrete Rocq type
/// (pair\<A, pair\<B, unit\>\>) but the runtime value is pair\<std::any,
/// std::any\>. Extends sep_ext_tuple_any to cover nested destructuring (fst
/// (snd vs)) rather than just fst.

#include "obj.h"
#include <utility>

#include "Datatypes.h"

namespace SepExtAnyNestedMatch {
using tuple = crane::obj;
template <typename M>
concept SymTypes = requires {
  typename M::sym;
  typename M::sym_semty;
};

template <SymTypes Ty> struct Destruct {
  using symbols_semty = tuple;

  static crane::obj
  get_second(typename Ty::sym, typename Ty::sym,
             const typename Datatypes::template List<typename Ty::sym> &,
             symbols_semty vs) {
    return crane::any_cast<std::pair<crane::obj, crane::obj>>(
        crane::any_cast<std::pair<crane::obj, crane::obj>>(std::move(vs))
            .second)
        .first;
  }
};
} // namespace SepExtAnyNestedMatch
