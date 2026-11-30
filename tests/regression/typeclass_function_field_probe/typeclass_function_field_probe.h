#pragma once
/// @file

#include <concepts>
#include <utility>

enum class Bool0;

struct Datatypes {
  static Bool0 negb(Bool0 b);
};

/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool0 { TRUE_, FALSE_ };
template <typename I, typename A>
concept HasEndo = requires {
  { I::endo(std::declval<A>()) } -> std::convertible_to<A>;
};

struct TypeclassFunctionFieldProbe {
  struct boolEndo {
    constexpr static Bool0 endo(Bool0 a0) { return Datatypes::negb(a0); }
  };

  static_assert(HasEndo<boolEndo, Bool0>);

  /// @tparam _tcI0 instance of class HasEndo
  template <typename _tcI0, typename T1>
    requires HasEndo<_tcI0, T1>
  static T1 use(const T1 &x) {
    return _tcI0::endo(_tcI0::endo(x));
  }

  static inline const Bool0 sample = use<boolEndo, Bool0>(Bool0::TRUE_);
};
