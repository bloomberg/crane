#pragma once
/// @file

namespace SepExtPropErasedUsing {
template <typename M>
concept OrderedType = requires {
  typename M::t;
};

template <OrderedType X> struct FMapList {
  /// This non-Prop member must still be emitted.
  static bool eq_key(typename X::t, typename X::t) { return true; }
};
} // namespace SepExtPropErasedUsing
