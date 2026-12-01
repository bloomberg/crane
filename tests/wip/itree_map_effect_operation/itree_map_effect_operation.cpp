#include "itree_map_effect_operation.h"

uint64_t ITreeMapEffectOperation::is_set(const std::string &name) {
  return <void, std::optional<std::string>,
  uint64_t>(
      [](const std::optional<std::string> &o) -> uint64_t {
        if (o.has_value()) {
          const std::string &_x = *o;
          return 1;
        } else {
          return 0;
        }
      },
      [&]() -> std::optional<std::string> {
        auto *v = std::getenv(name.c_str());
        return v ? std::optional<std::string>(v) : std::optional<std::string>();
      }());
}

uint64_t ITreeMapEffectOperation::set_then_check(const std::string &name) {
  setenv(name.c_str(), std::string("a").c_str(), 1);
  return is_set(name);
}
