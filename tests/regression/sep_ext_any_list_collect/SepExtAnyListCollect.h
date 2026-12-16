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
    auto go = [&](const typename Datatypes::Nat &n0,
                  typename Datatypes::template List<tuple> acc)
        -> typename Datatypes::template List<tuple> {
      typename Datatypes::template List<tuple> cur_acc = std::move(acc);
      const typename Datatypes::Nat *cur_n0 = &n0;
      while (const auto *s =
                 std::get_if<typename Datatypes::Nat::S>(&cur_n0->v())) {
        const auto &[n_] = *s;
        cur_acc =
            Datatypes::template List<tuple>::cons(default_, std::move(cur_acc));
        cur_n0 = n_.get();
      }
      return cur_acc;
    };
    return go(n, Datatypes::template List<tuple>::nil());
  }

  static crane::obj
  head_first(typename Ty::sym,
             const typename Datatypes::template List<typename Ty::sym> &,
             const typename Datatypes::template List<symbols_semty> &l,
             crane::obj default_) {
    if (std::holds_alternative<
            typename Datatypes::template List<symbols_semty>::Nil>(l.v())) {
      return default_;
    }
    const auto &[vs, _] =
        std::get<typename Datatypes::template List<symbols_semty>::Cons>(l.v());
    return crane::any_cast<std::pair<crane::obj, crane::obj>>(vs).first;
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
