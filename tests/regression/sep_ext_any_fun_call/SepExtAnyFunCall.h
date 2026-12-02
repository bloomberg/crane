#pragma once
/// @file
/// WIP: When a function type is computed by a Fixpoint (via symbols_semty) and
/// stored in a sigT, retrieving it with projT2 yields std::any. Crane either
/// generates a "throw logic_error" stub or code that calls std::any as a
/// function.

#include "crane_fn.h"
#include <utility>

#include "Datatypes.h"
#include "Specif.h"

namespace SepExtAnyFunCall {
using tuple = crane::obj;
template <typename M>
concept SymTypes = requires {
  typename M::sym;
  typename M::sym_semty;
};

template <SymTypes Ty> struct Actions {
  using symbols_semty = tuple;
  using entry = typename Specif::template SigT<
      typename Datatypes::template List<typename Ty::sym>,
      crane::fn<bool(symbols_semty)>>;

  template <typename F1>
  static entry
  make_entry(const typename Datatypes::template List<typename Ty::sym> &gamma,
             F1 &&f) {
    return Specif::template SigT<
        typename Datatypes::template List<typename Ty::sym>,
        crane::fn<bool(crane::obj)>>::existt(gamma, crane_erase_fn<bool>(f));
  }

  static bool apply_entry(const entry &p, symbols_semty x) {
    return p.projT2()(std::move(x));
  }
};
} // namespace SepExtAnyFunCall
