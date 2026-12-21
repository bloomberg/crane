#include "env.h"

std::optional<std::string> Env::set_and_get(const std::string &name,
                                            const std::string &value) {
  setenv(name.c_str(), value.c_str(), 1);
  auto value0 = std::getenv(name.c_str());
  return value0 ? std::optional<std::string>(value0)
                : std::optional<std::string>();
}

std::optional<std::string> Env::set_unset_get(const std::string &name,
                                              const std::string &value) {
  setenv(name.c_str(), value.c_str(), 1);
  unsetenv(name.c_str());
  auto value0 = std::getenv(name.c_str());
  return value0 ? std::optional<std::string>(value0)
                : std::optional<std::string>();
}

std::optional<std::string> Env::get_missing(const std::string &name) {
  auto value = std::getenv(name.c_str());
  return value ? std::optional<std::string>(value)
               : std::optional<std::string>();
}
