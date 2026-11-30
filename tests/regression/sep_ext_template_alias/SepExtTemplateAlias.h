#pragma once
/// @file

namespace SepExtTemplateAlias {
template <typename M>
concept OT = requires {
  typename M::t;
};

template <OT X> struct WFacts_fun {
  using foo = typename X::t;
};

/// Module abbreviation without explicit parameters — Rocq's extraction
/// eta-reduces this to MEident(WFacts_fun).  The generated C++ alias
/// must carry the template parameter from the module type.
template <OT X> using WFacts = WFacts_fun<X>;
} // namespace SepExtTemplateAlias
