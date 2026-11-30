#include "unused_pair_binding_redefinition.h"

uint64_t UnusedPairBindingRedefinition::f(uint64_t a) {
  uint64_t x;
  auto [_, _] = [&]() {
    List<uint64_t> l = List<uint64_t>::cons(
        UINT64_C(0), List<uint64_t>::cons(UINT64_C(0), List<uint64_t>::nil()));
    std::pair<uint64_t, uint64_t> acc = std::make_pair(a, a);
    if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v_mut())) {
      return acc;
    } else {
      return std::make_pair(a, a);
    }
  }();
  x = 0;
  auto [_, _] = [&]() {
    List<uint64_t> l =
        List<uint64_t>::cons(a, List<uint64_t>::cons(a, List<uint64_t>::nil()));
    std::pair<bool, bool> acc = std::make_pair(true, true);
    if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v_mut())) {
      return std::make_pair(true, true);
    } else {
      return acc;
    }
  }();
  return x + 5;
}

uint64_t UnusedPairBindingRedefinition::g(uint64_t a) {
  uint64_t x;
  auto [p, _] = [&]() {
    List<uint64_t> l = List<uint64_t>::cons(
        UINT64_C(0), List<uint64_t>::cons(UINT64_C(0), List<uint64_t>::nil()));
    std::pair<uint64_t, uint64_t> acc = std::make_pair(a, a);
    if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v_mut())) {
      return acc;
    } else {
      return std::make_pair(a, a);
    }
  }();
  x = p;
  auto [p0, q] = [&]() {
    List<uint64_t> l =
        List<uint64_t>::cons(a, List<uint64_t>::cons(a, List<uint64_t>::nil()));
    std::pair<uint64_t, uint64_t> acc =
        std::make_pair(UINT64_C(3), UINT64_C(4));
    if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v_mut())) {
      return std::make_pair(UINT64_C(1), UINT64_C(2));
    } else {
      return acc;
    }
  }();
  return x + p0 + q;
}
