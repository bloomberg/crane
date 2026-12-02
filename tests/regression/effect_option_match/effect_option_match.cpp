#include "effect_option_match.h"

std::string EffectOptionMatch::show_or_default(const std::string &name,
                                               const std::string &default_) {
  std::optional<std::string> mv = [&]() -> std::optional<std::string> {
    auto *v = std::getenv(name.c_str());
    return v ? std::optional<std::string>(v) : std::optional<std::string>();
  }();
  if (mv.has_value()) {
    const std::string &v = *mv;
    return v;
  }
  return default_;
}

std::string EffectOptionMatch::show_or_ask(const std::string &name) {
  std::optional<std::string> mv = [&]() -> std::optional<std::string> {
    auto *v = std::getenv(name.c_str());
    return v ? std::optional<std::string>(v) : std::optional<std::string>();
  }();
  if (mv.has_value()) {
    const std::string &v = *mv;
    return v;
  }
  std::cout << std::string("Not set, enter value:") << '\n';
  return []() -> std::string {
    std::string _r;
    std::getline(std::cin, _r);
    return _r;
  }();
}

std::string EffectOptionMatch::get_first_set(const List<std::string> &names) {
  if (std::holds_alternative<List<std::string>::Nil>(names.v())) {
    return "none";
  } else {
    const auto &[n, rest] = std::get<List<std::string>::Cons>(names.v());
    std::optional<std::string> mv = [&]() -> std::optional<std::string> {
      auto *v = std::getenv(n.c_str());
      return v ? std::optional<std::string>(v) : std::optional<std::string>();
    }();
    if (mv.has_value()) {
      const std::string &v = *mv;
      return v;
    }
    auto &&_sv0 = *rest;
    if (std::holds_alternative<List<std::string>::Nil>(_sv0.v())) {
      return "none";
    } else {
      const auto &[n2, _] = std::get<List<std::string>::Cons>(_sv0.v());
      std::optional<std::string> mv2 = [&]() -> std::optional<std::string> {
        auto *v = std::getenv(n2.c_str());
        return v ? std::optional<std::string>(v) : std::optional<std::string>();
      }();
      if (mv2.has_value()) {
        const std::string &v2 = *mv2;
        return v2;
      }
      return "none";
    }
  }
}

bool EffectOptionMatch::set_and_verify(const std::string &name,
                                       const std::string &value) {
  setenv(name.c_str(), value.c_str(), 1);
  std::optional<std::string> mv = [&]() -> std::optional<std::string> {
    auto *v = std::getenv(name.c_str());
    return v ? std::optional<std::string>(v) : std::optional<std::string>();
  }();
  if (mv.has_value()) {
    return true;
  }
  return false;
}

std::optional<std::string>
EffectOptionMatch::find_env_value(const List<std::string> &names) {
  if (std::holds_alternative<List<std::string>::Nil>(names.v())) {
    return std::optional<std::string>();
  } else {
    const auto &[name, rest] = std::get<List<std::string>::Cons>(names.v());
    std::optional<std::string> mv = [&]() -> std::optional<std::string> {
      auto *v = std::getenv(name.c_str());
      return v ? std::optional<std::string>(v) : std::optional<std::string>();
    }();
    return mv.has_value() ? std::make_optional<std::string>(*mv)
                          : find_env_value(*rest);
  }
}
