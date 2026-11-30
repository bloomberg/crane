#pragma once
/// @file

#include <cstdint>
#include <utility>

namespace SepExtAliasClash {
/// Regression test: module alias inside a functor body shares the same
/// short name as a top-level module.  Before the fix, extracting any
/// function that caused the whole file to be included (needed_mp_all)
/// would trigger an `error_module_clash` crash because `pp_modname` on the
/// inner <tt>Module Impl := \.\.\.</tt> registered the name in the visible
/// scope,
/// clashing with the outer `Module Impl`.
template <typename M>
concept Sig = requires {
  typename M::t;
};

template <Sig S> struct ImplFn {
  static typename S::t foo(typename S::t x) { return x; }
};

template <Sig ST> struct LemmasFn {
  using Impl = ImplFn<ST>;

  static typename ST::t bar(typename ST::t x0_) {
    return Impl::foo(std::move(x0_));
  }
};

struct MySig {
  using t = uint64_t;
};

using Impl = ImplFn<MySig>;
using Lemmas = LemmasFn<MySig>;
} // namespace SepExtAliasClash
