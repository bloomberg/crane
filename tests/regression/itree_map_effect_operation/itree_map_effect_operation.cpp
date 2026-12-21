#include "itree_map_effect_operation.h"

uint64_t ITreeMapEffectOperation::is_set(const std::string &name) {
  auto f = [](const std::optional<std::string> &o) -> uint64_t {
    if (o.has_value()) {
      return 1;
    }
    return 0;
  };
  auto value = std::getenv(name.c_str());
  std::optional<std::string> get_env1 =
      value ? std::optional<std::string>(value) : std::optional<std::string>();
  return std::move(f)(std::move(get_env1));
}

uint64_t ITreeMapEffectOperation::set_then_check(const std::string &name) {
  setenv(name.c_str(), std::string("a").c_str(), 1);
  return is_set(name);
}
