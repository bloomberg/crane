#pragma once
/// @file
/// Regression: accessing a nullary field through a 3-level nested module
/// path inside a functor must emit () in C++.
/// Pattern: R.M.L.val where R is a functor parameter whose module type
/// declares nested sub-modules M and L, with val being a nullary field
/// at the leaf.
/// This mirrors the TabT.R.Ty.SigmaEnum and D.Defs.NtSet.empty patterns
/// in the parse-a-lot benchmark.

#include <concepts>
#include <cstdint>

namespace SepExtNullaryDeepPath {
template <typename M>
concept Leaf = requires {
  requires (requires {
    {
      M::val
    }
    -> std::convertible_to<uint64_t>;
  } || requires {
    {
      M::val()
    }
    -> std::convertible_to<uint64_t>;
  });
  requires (requires {
    {
      M::extra
    }
    -> std::convertible_to<uint64_t>;
  } || requires {
    {
      M::extra()
    }
    -> std::convertible_to<uint64_t>;
  });
};
template <typename M>
concept Mid = requires {
  requires Leaf<typename M::L>;
};
template <typename M>
concept Root = requires {
  requires Mid<typename M::M>;
};

template <Root R> struct Worker {
  static const uint64_t &deep_val() {
    static const uint64_t v = [] {
      if constexpr (requires { R::M::L::val(); }) return R::M::L::val();
      else return R::M::L::val;
    }();
    return v;
  }

  static const uint64_t &deep_extra() {
    static const uint64_t v = [] {
      if constexpr (requires { R::M::L::extra(); }) return R::M::L::extra();
      else return R::M::L::extra;
    }();
    return v;
  }

  static const uint64_t &deep_sum() {
    static const uint64_t v = [] {
      if constexpr (requires { R::M::L::val(); }) return R::M::L::val();
      else return R::M::L::val;
    }() + [] {
      if constexpr (requires { R::M::L::extra(); }) return R::M::L::extra();
      else return R::M::L::extra;
    }();
    return v;
  }
};
} // namespace SepExtNullaryDeepPath
