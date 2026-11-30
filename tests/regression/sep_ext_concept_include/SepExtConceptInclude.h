#pragma once
/// @file

#include <concepts>

namespace SepExtConceptInclude {
template <typename M>
concept BaseType = requires {
  typename M::t;
  requires (requires {
    {
      M::default_
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::default_()
    }
    -> std::convertible_to<typename M::t>;
  });
};
/// DerivedType is a pure alias for BaseType.
/// This triggers the concept alias path: concept DerivedType = BaseType\<M\>;
template <typename M>
concept DerivedType = BaseType<M>;

template <DerivedType X> struct Use {
  static const typename X::t &get_default() {
    static const typename X::t v = [] {
      if constexpr (requires { X::default_(); }) return X::default_();
      else return X::default_;
    }();
    return v;
  }
};
} // namespace SepExtConceptInclude
