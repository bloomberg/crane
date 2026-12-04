#pragma once
/// @file
/// Crane bug: a class declared in a nested `Module` whose field is an `EqDec`
/// was written as a concept at the top of the header, ahead of the file-scope
/// `template <typename A> using EqDec = ...;` its requirement
/// `{ I::t_dec() } -> std::convertible_to<EqDec<typename I::t>>` names, so the
/// header did not compile: `use of undeclared identifier 'EqDec'`. The same
/// class at the file module's top level was written after the alias. The
/// elements that move ahead of the concepts (a `using` has no forward
/// declaration) were found from the field types of the classes at the top of
/// each file only; those of a nested module's classes, whose concepts go to the
/// top of the file as well, now count too, except what the nested module itself
/// declares. Expected: `g = true`.

#include "fn.h"
#include "obj.h"
#include <concepts>

/// The `EqDec` class gives a decision procedure for a particular setoid
/// equality.
template <typename A> using EqDec = crane::fn<bool(A, A)>;
template <typename I>
concept C = requires {
  typename I::t;
  { I::t_dec() } -> std::convertible_to<EqDec<typename I::t>>;
} && (requires {
  {
    I::get()
  }
  -> std::convertible_to<typename I::t>;
} || requires {
  {
    I::get
  }
  -> std::convertible_to<typename I::t>;
});

struct EquivDec {
  template <typename A>
  static bool equiv_dec(const std::type_identity_t<EqDec<A>> &eqDec, const A &x,
                        const A &x0);
};

struct NestedModuleConceptBeforeAlias {
  struct Inner {
    using t = crane::obj;
    static bool bool_dec(bool x, bool y);

    struct c {
      using t = bool;

      static constexpr EqDec<bool> t_dec() { return bool_dec; }

      static constexpr bool get() { return true; }
    };

    static_assert(C<c>);
    static inline const bool g =
        (EquivDec::equiv_dec<bool>(c::t_dec(), c::get(), c::get()) ? true
                                                                   : false);
  };
};

template <typename A>
bool EquivDec::equiv_dec(const std::type_identity_t<EqDec<A>> &eqDec,
                         const A &x, const A &x0) {
  return eqDec(x, x0);
}
