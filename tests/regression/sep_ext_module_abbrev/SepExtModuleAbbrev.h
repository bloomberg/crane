#pragma once
/// @file

namespace SepExtModuleAbbrev {
template <typename M>
concept OrderedType = requires {
  typename M::t;
};
template <typename M>
concept WS = requires {
  requires OrderedType<typename M::E>;
  typename M::key;
};

/// Base functor: takes two module args and does something.
template <OrderedType X, WS M> struct OrdFacts {
  static bool key_eq(typename M::key, typename M::key) { return true; }

  static bool ord_eq(typename X::t, typename X::t) { return true; }
};

/// Bug 3: inside the struct, using ME := M.E needs typename M::E.
template <WS M> struct KeyFacts {
  using ME = typename M::E;
};

/// Module abbreviation: M (P : WS) := OrdFacts P.E P Bug 2: should extract to
/// struct WFacts : OrdFacts\<typename P::E, P\> {} Bug 3: the P.E arg needs
/// typename.
template <WS P> struct WFacts : OrdFacts<typename P::E, P> {};
} // namespace SepExtModuleAbbrev
