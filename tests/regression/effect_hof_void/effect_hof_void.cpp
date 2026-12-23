#include "effect_hof_void.h"

std::string EffectHofVoid::concrete_use() {
  return apply_then_return(
      [](std::string _x0) {
        std::cout << _x0 << '\n';
        return std::monostate{};
      },
      "hello");
}

void EffectHofVoid::set_wrapper(const std::string &v, const std::string &k) {
  setenv(k.c_str(), v.c_str(), 1);
}

void EffectHofVoid::concrete_set() { set_wrapper("myval", "mykey"); }
