// Copyright 2025 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#ifndef INCLUDED_CRANE_ACTION
#define INCLUDED_CRANE_ACTION

#include "crane_itree.h"

#include <utility>

// The dictionaries the erased mode's monad presents when a generic definition
// asks for one.  An erased tree is its result, its events performed where they
// are written, so what a generic definition can hold and hand on is an action
// that has not run: a [crane::fn] of no arguments.  Its answer is a value, so
// [unit] is [std::monostate] here, as in any type argument.
//
// Parameterised by the event family, as the Rocq instances are, and unused.
template <typename E = void> struct Functor_action {
  template <typename A> using F = crane::fn<A()>;

  template <typename A, typename B>
  static F<B> fmap(crane::fn<B(A)> f, F<A> t) {
    return [f = std::move(f), t = std::move(t)]() -> B { return f(t()); };
  }
};

template <typename E = void> struct Monad_action {
  template <typename A> using m = crane::fn<A()>;

  template <typename A> static m<A> ret(A x) {
    return [x = std::move(x)]() -> A { return x; };
  }

  template <typename A, typename B>
  static m<B> bind(m<A> t, crane::fn<m<B>(A)> k) {
    return [t = std::move(t), k = std::move(k)]() -> B { return k(t())(); };
  }
};

template <typename E = void> struct MonadIter_action {
  template <typename A> using M = crane::fn<A()>;

  template <typename R, typename I, typename Step>
  static M<R> iter(Step step, I i) {
    return [step = std::move(step), i = std::move(i)]() -> R {
      return itree_iter([&step](I s) { return step(std::move(s))(); }, i);
    };
  }
};

#endif // INCLUDED_CRANE_ACTION
