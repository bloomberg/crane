#include "effect_complex_args.h"

void EffectComplexArgs::set_prefixed(const std::string &prefix,
                                     const std::string &suffix,
                                     const std::string &value) {
  setenv((prefix + suffix).substr(0, 16777211).c_str(), value.c_str(), 1);
}

void EffectComplexArgs::set_with_value(const std::string &key,
                                       const std::string &prefix,
                                       const std::string &suffix) {
  setenv(key.c_str(), (prefix + suffix).substr(0, 16777211).c_str(), 1);
}

std::optional<std::string>
EffectComplexArgs::get_prefixed(const std::string &prefix,
                                const std::string &suffix) {
  return [&]() -> std::optional<std::string> {
    auto *v = std::getenv((prefix + suffix).substr(0, 16777211).c_str());
    return v ? std::optional<std::string>(v) : std::optional<std::string>();
  }();
}

void EffectComplexArgs::print_concat(const std::string &a,
                                     const std::string &b) {
  std::cout << (a + b).substr(0, 16777211) << '\n';
}

std::optional<std::string>
EffectComplexArgs::round_trip(const std::string &prefix,
                              const std::string &suffix,
                              const std::string &value) {
  std::string key = (prefix + suffix).substr(0, 16777211);
  setenv(key.c_str(), value.c_str(), 1);
  return [&]() -> std::optional<std::string> {
    auto *v = std::getenv(key.c_str());
    return v ? std::optional<std::string>(v) : std::optional<std::string>();
  }();
}

void EffectComplexArgs::deep_concat(const std::string &a, const std::string &b,
                                    const std::string &c) {
  setenv(((a + b).substr(0, 16777211) + c).substr(0, 16777211).c_str(),
         std::string("value").c_str(), 1);
}

void EffectComplexArgs::chain_with_concat(const std::string &name) {
  std::optional<std::string> r = [&]() -> std::optional<std::string> {
    auto *v = std::getenv(name.c_str());
    return v ? std::optional<std::string>(v) : std::optional<std::string>();
  }();
  if (r.has_value()) {
    const std::string &v = *r;
    setenv((std::string("COPY_") + name).substr(0, 16777211).c_str(), v.c_str(),
           1);
    return;
  } else {
    return;
  }
}

void EffectComplexArgs::unset_prefixed(const std::string &prefix,
                                       const std::string &suffix) {
  unsetenv((prefix + suffix).substr(0, 16777211).c_str());
}
