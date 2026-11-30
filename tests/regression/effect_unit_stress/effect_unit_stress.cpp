#include "effect_unit_stress.h"

void EffectUnitStress::ret_tt_simple() {}

void EffectUnitStress::ret_tt_after_bind() {}

void EffectUnitStress::ret_tt_after_effect() {
  std::cout << std::string("x") << '\n';
}

std::string EffectUnitStress::bind_identity() {
  return []() -> std::string {
    std::string _r;
    std::getline(std::cin, _r);
    return _r;
  }();
}

uint64_t EffectUnitStress::bind_ignore() {
  std::string _x;
  std::getline(std::cin, _x);
  return 0;
}

void EffectUnitStress::conditional_tt(bool) {}

void EffectUnitStress::conditional_mixed(bool b) {
  if (b) {
    std::cout << std::string("yes") << '\n';
  }
}

std::pair<std::string, std::string> EffectUnitStress::pair_of_effects() {
  std::string a;
  std::getline(std::cin, a);
  std::string b;
  std::getline(std::cin, b);
  return std::make_pair(std::move(a), std::move(b));
}

std::string EffectUnitStress::nat_dispatch(uint64_t n) {
  if (n <= 0) {
    return "zero";
  }
  uint64_t n0 = n - 1;
  if (n0 <= 0) {
    return "one";
  }
  return "many";
}

int64_t EffectUnitStress::let_pure_in_monadic() {
  std::string s;
  std::getline(std::cin, s);
  int64_t n = static_cast<int64_t>(std::string_view{s}.size());
  int64_t m = static_cast<int64_t>((static_cast<uint64_t>(n) + 1) &
                                   UINT64_C(9223372036854775807));
  return m;
}

std::string EffectUnitStress::nested_if_monadic(bool b1, bool b2) {
  if (b1) {
    if (b2) {
      return "both";
    }
    return "first";
  }
  if (b2) {
    return "second";
  }
  return "neither";
}

std::optional<uint64_t> EffectUnitStress::safe_head(const List<uint64_t> &xs) {
  if (std::holds_alternative<typename List<uint64_t>::Nil>(xs.v())) {
    std::cout << std::string("empty!") << '\n';
    return std::optional<uint64_t>();
  } else {
    const auto &[a0, _] = std::get<typename List<uint64_t>::Cons>(xs.v());
    return std::make_optional<uint64_t>(a0);
  }
}
