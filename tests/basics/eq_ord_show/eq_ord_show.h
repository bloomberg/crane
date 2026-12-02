#pragma once
/// @file

#include <concepts>
#include <cstdint>
#include <string>
#include <string_view>
#include <utility>

template <typename I, typename A>
concept Eq = requires {
  { I::eqb(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
  {
    I::neqb(std::declval<A>(), std::declval<A>())
  } -> std::convertible_to<bool>;
};
template <typename I, typename A>
concept Ord = requires {
  { I::lt(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
  { I::le(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
  { I::gt(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
  { I::ge(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
};
template <typename I, typename A>
concept Show = requires {
  { I::show(std::declval<A>()) } -> std::convertible_to<std::string>;
};

struct NatEq {
  constexpr static bool eqb(uint64_t a0, uint64_t a1) { return a0 == a1; }

  constexpr static bool neqb(uint64_t x, uint64_t y) { return !(x == y); }
};

static_assert(Eq<NatEq, uint64_t>);

struct NatOrd {
  constexpr static bool lt(uint64_t a0, uint64_t a1) { return a0 < a1; }

  constexpr static bool le(uint64_t a0, uint64_t a1) { return a0 <= a1; }

  constexpr static bool gt(uint64_t x, uint64_t y) { return y < x; }

  constexpr static bool ge(uint64_t x, uint64_t y) { return y <= x; }
};

static_assert(Ord<NatOrd, uint64_t>);

struct NatShow {
  static std::string show(uint64_t) { return "<nat>"; }
};

static_assert(Show<NatShow, uint64_t>);

template <typename EqI, typename A>
  requires Eq<EqI, A>
bool is_equal(const A &x, const A &y) {
  return EqI::eqb(x, y);
}

template <typename EqI, typename A>
  requires Eq<EqI, A>
bool is_different(const A &x, const A &y) {
  return EqI::neqb(x, y);
}

template <typename OrdI, typename EqI, typename A>
  requires Ord<OrdI, A> && Eq<EqI, A>
bool is_less_than(const A &x, const A &y) {
  return OrdI::lt(x, y);
}

template <typename OrdI, typename EqI, typename A>
  requires Ord<OrdI, A> && Eq<EqI, A>
bool is_less_or_equal(const A &x, const A &y) {
  return OrdI::le(x, y);
}

enum class Ordering { LT, EQ, GT };

template <typename OrdI, typename EqI, typename A>
  requires Ord<OrdI, A> && Eq<EqI, A>
Ordering compare(const A &x, const A &y) {
  if (OrdI::lt(x, y)) {
    return Ordering::LT;
  }
  if (EqI::eqb(x, y)) {
    return Ordering::EQ;
  }
  return Ordering::GT;
}

template <typename ShowI, typename A>
  requires Show<ShowI, A>
std::string to_string(const A &x) {
  return ShowI::show(x);
}

template <typename ShowI, typename EqI, typename A>
  requires Show<ShowI, A> && Eq<EqI, A>
std::string show_if_equal(const A &x, const A &y) {
  if (EqI::eqb(x, y)) {
    return ShowI::show(x);
  }
  return "not equal";
}

template <typename ShowI, typename OrdI, typename EqI, typename A>
  requires Show<ShowI, A> && Ord<OrdI, A> && Eq<EqI, A>
std::string show_comparison(const A &x, const A &y) {
  if (OrdI::lt(x, y)) {
    return ((ShowI::show(x) + std::string(" < ")).substr(0, 16777211) +
            ShowI::show(y))
               .substr(0, 16777211);
  }
  if (EqI::eqb(x, y)) {
    return ((ShowI::show(x) + std::string(" = ")).substr(0, 16777211) +
            ShowI::show(y))
               .substr(0, 16777211);
  }
  return ((ShowI::show(x) + std::string(" > ")).substr(0, 16777211) +
          ShowI::show(y))
             .substr(0, 16777211);
}

const bool test_eq_true = is_equal<NatEq, uint64_t>(UINT64_C(42), UINT64_C(42));
const bool test_eq_false =
    is_equal<NatEq, uint64_t>(UINT64_C(42), UINT64_C(43));
const bool test_neq_true =
    is_different<NatEq, uint64_t>(UINT64_C(42), UINT64_C(43));
const bool test_neq_false =
    is_different<NatEq, uint64_t>(UINT64_C(42), UINT64_C(42));
const bool test_lt_true =
    is_less_than<NatOrd, NatEq, uint64_t>(UINT64_C(10), UINT64_C(20));
const bool test_lt_false =
    is_less_than<NatOrd, NatEq, uint64_t>(UINT64_C(20), UINT64_C(10));
const Ordering test_compare_lt =
    compare<NatOrd, NatEq, uint64_t>(UINT64_C(10), UINT64_C(20));
const Ordering test_compare_eq =
    compare<NatOrd, NatEq, uint64_t>(UINT64_C(15), UINT64_C(15));
const Ordering test_compare_gt =
    compare<NatOrd, NatEq, uint64_t>(UINT64_C(20), UINT64_C(10));
const std::string test_show = to_string<NatShow, uint64_t>(UINT64_C(42));
