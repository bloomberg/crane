#pragma once
/// @file
/// WIP: A list of Fixpoint-computed tuples (symbols_semty) has element type
/// erased to std::any. Accessing tuple components of list elements (e.g. fst on
/// the head) generates .first on std::any, which fails to compile.

#include "obj.h"
#include <utility>
#include <variant>

#include "Datatypes.h"

namespace SepExtAnyListCollect {
using tuple = crane::obj;
template <typename M>
concept SymTypes = requires {
  typename M::sym;
  typename M::sym_semty;
};

template <SymTypes Ty> struct ListCollect {
  using symbols_semty = tuple;

  static typename Datatypes::template List<symbols_semty>
  collect(typename Ty::sym,
          const typename Datatypes::template List<typename Ty::sym> &,
          const typename Datatypes::Nat &n, symbols_semty default_) {
    typename Datatypes::template List<symbols_semty> acc =
        Datatypes::template List<symbols_semty>::nil();
    // Tail recursion as a loop.
    typename Datatypes::template List<symbols_semty> cur_acc = std::move(acc);
    const typename Datatypes::Nat *cur_n0 = &n;
    while (true) {
      if (std::holds_alternative<typename Datatypes::Nat::O>(cur_n0->v())) {
        return cur_acc;
      } else {
        const auto &[n_] = std::get<typename Datatypes::Nat::S>(cur_n0->v());
        cur_acc = Datatypes::template List<symbols_semty>::cons(
            default_, std::move(cur_acc));
        cur_n0 = n_.get();
      }
    }
  }

  static crane::obj
  head_first(typename Ty::sym,
             const typename Datatypes::template List<typename Ty::sym> &,
             const typename Datatypes::template List<symbols_semty> &l,
             crane::obj default_) {
    if (std::holds_alternative<
            typename Datatypes::template List<symbols_semty>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[vs, _] =
          std::get<typename Datatypes::template List<symbols_semty>::Cons>(
              l.v());
      return crane::any_cast<std::pair<crane::obj, crane::obj>>(vs).first;
    }
  }

  static crane::obj collect_and_get_first(
      typename Ty::sym x,
      const typename Datatypes::template List<typename Ty::sym> &xs,
      const typename Datatypes::Nat &n, symbols_semty default_tuple,
      crane::obj default_val) {
    return head_first(x, xs, collect(x, xs, n, std::move(default_tuple)),
                      std::move(default_val));
  }
};
} // namespace SepExtAnyListCollect
