#pragma once
/// @file

#include <concepts>
#include <utility>

enum class Bool_;

struct Datatypes {
  static Bool_ negb(Bool_ b);
};

/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };
template <typename I, typename A>
concept HasEndo = requires {
  { I::endo(std::declval<A>()) } -> std::convertible_to<A>;
};

struct TypeclassFunctionFieldProbe {
  struct boolEndo {
    static constexpr Bool_ endo(Bool_ b) { return Datatypes::negb(b); }
  };

  static_assert(HasEndo<boolEndo, Bool_>);

  template <typename HasEndoI, typename A>
    requires HasEndo<HasEndoI, A>
  static A use(const A &x) {
    return HasEndoI::endo(HasEndoI::endo(x));
  }

  static inline const Bool_ sample = use<boolEndo, Bool_>(Bool_::TRUE_);
};
