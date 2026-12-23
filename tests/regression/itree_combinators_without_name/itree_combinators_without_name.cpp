#include "itree_combinators_without_name.h"

uint64_t ItreeCombinatorsWithoutName::t() {
  auto f = [](uint64_t n) {
    std::cout << "a";
    return n + 1;
  };
  auto f1 = [](uint64_t n) { return n * 2; };
  return std::move(f1)(std::move(f)(UINT64_C(3)));
}

uint64_t ItreeCombinatorsWithoutName::t_subst() {
  auto f = [](uint64_t n) { return n + 1; };
  return std::move(f)([]() {
    std::cout << "a";
    return UINT64_C(1);
  }());
}

void ItreeCombinatorsWithoutName::spin() {
  {
    auto f = []() { std::cout << "a"; };
    while (true) {
      f();
    }
  }
}
