#include "effect_option_string.h"

std::string EffectOptionString::let_option_match(const std::string &name) {
  auto value = std::getenv(name.c_str());
  std::optional<std::string> r =
      value ? std::optional<std::string>(value) : std::optional<std::string>();
  std::string s;
  if (r.has_value()) {
    const std::string &v = *r;
    s = v;
  } else {
    s = "unknown";
  }
  return s;
}

std::string EffectOptionString::bind_option_match(const std::string &name) {
  auto value = std::getenv(name.c_str());
  std::optional<std::string> r =
      value ? std::optional<std::string>(value) : std::optional<std::string>();
  return [&]() -> std::string {
    if (r.has_value()) {
      const std::string &v = *r;
      return v;
    }
    return "fallback";
  }();
}

std::string
EffectOptionString::option_effect_or_literal(const std::string &name) {
  auto value = std::getenv(name.c_str());
  std::optional<std::string> r =
      value ? std::optional<std::string>(value) : std::optional<std::string>();
  if (r.has_value()) {
    std::string line;
    std::getline(std::cin, line);
    return line;
  }
  return "no_input";
}

std::string EffectOptionString::nested_option(const std::string &n1,
                                              const std::string &n2) {
  auto value = std::getenv(n1.c_str());
  std::optional<std::string> r1 =
      value ? std::optional<std::string>(value) : std::optional<std::string>();
  if (r1.has_value()) {
    const std::string &v1 = *r1;
    auto value0 = std::getenv(n2.c_str());
    std::optional<std::string> r2 = value0 ? std::optional<std::string>(value0)
                                           : std::optional<std::string>();
    if (r2.has_value()) {
      const std::string &v2 = *r2;
      return (v1 + ("/" + v2).substr(0, 16777211)).substr(0, 16777211);
    }
    return v1;
  }
  return "none";
}

void EffectOptionString::option_then_effect(const std::string &name) {
  auto value = std::getenv(name.c_str());
  std::optional<std::string> r =
      value ? std::optional<std::string>(value) : std::optional<std::string>();
  std::string msg;
  if (r.has_value()) {
    const std::string &v = *r;
    msg = v;
  } else {
    msg = "not_set";
  }
  std::cout << msg << '\n';
}

int64_t EffectOptionString::option_int(const std::string &name) {
  auto value = std::getenv(name.c_str());
  std::optional<std::string> r =
      value ? std::optional<std::string>(value) : std::optional<std::string>();
  int64_t len;
  if (r.has_value()) {
    const std::string &v = *r;
    len = static_cast<int64_t>(std::string_view{v}.size());
  } else {
    len = INT64_C(0);
  }
  return len;
}
