#pragma once
/// @file
/// Regression: nullary field accessed through a local module alias in a
/// functor body must be called with () in C++.
/// Pattern: functor Worker takes (C : Config), creates a local alias
/// Module MyV := C.V, then accesses MyV.empty. In C++ this becomes
/// using MyV = typename C::V; and MyV::empty should be MyV::empty().
/// Mirrors the ConcreteTable pattern where
/// using reFS = typename R::Defs::reFS; and reFS::empty is missing (),
/// and the Impl0 pattern where Memo::emptyMemo is missing ().

#include <concepts>
#include <cstdint>

namespace SepExtNullaryModuleAlias {
template <typename M>
concept HasVal = requires {
  typename M::t;
  requires (requires {
    {
      M::empty
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::empty()
    }
    -> std::convertible_to<typename M::t>;
  });
};
template <typename M>
concept Config = requires {
  requires HasVal<typename M::V>;
  requires (requires {
    {
      M::default_val
    }
    -> std::convertible_to<uint64_t>;
  } || requires {
    {
      M::default_val()
    }
    -> std::convertible_to<uint64_t>;
  });
};

template <Config C> struct Worker {
  using MyV = typename C::V;

  static const typename MyV::t &get_empty() {
    static const typename MyV::t v = MyV::empty();
    return v;
  }

  static const uint64_t &get_default() {
    static const uint64_t v = [] {
      if constexpr (requires { C::default_val(); }) return C::default_val();
      else return C::default_val;
    }();
    return v;
  }
};
} // namespace SepExtNullaryModuleAlias
