#include "effect_bare_void.h"

void EffectBareVoid::just_print(const std::string &msg) {
  std::cout << msg << '\n';
}

void EffectBareVoid::just_set(const std::string &k, const std::string &v) {
  setenv(k.c_str(), v.c_str(), 1);
}

void EffectBareVoid::print_then_ret(const std::string &msg) {
  std::cout << msg << '\n';
}

void EffectBareVoid::cond_print(bool flag, const std::string &msg) {
  if (flag) {
    std::cout << msg << '\n';
  }
}

void EffectBareVoid::set_then_print(const std::string &k,
                                    const std::string &v) {
  setenv(k.c_str(), v.c_str(), 1);
  std::cout << v << '\n';
}

std::string EffectBareVoid::just_read() {
  return []() -> std::string {
    std::string _r;
    std::getline(std::cin, _r);
    return _r;
  }();
}

std::optional<std::string>
EffectBareVoid::just_get_env(const std::string &name) {
  return [&]() -> std::optional<std::string> {
    auto *v = std::getenv(name.c_str());
    return v ? std::optional<std::string>(v) : std::optional<std::string>();
  }();
}
