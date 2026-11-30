#include "effect_deep_compose.h"

int64_t EffectDeepCompose::timed_env_op(const std::string &name,
                                        const std::string &value) {
  int64_t t1 = static_cast<int64_t>(
      std::chrono::duration_cast<std::chrono::milliseconds>(
          std::chrono::steady_clock::now().time_since_epoch())
          .count());
  setenv(name.c_str(), value.c_str(), 1);
  std::cout << std::string("env set") << '\n';
  int64_t t2 = static_cast<int64_t>(
      std::chrono::duration_cast<std::chrono::milliseconds>(
          std::chrono::steady_clock::now().time_since_epoch())
          .count());
  return static_cast<int64_t>(
      (static_cast<uint64_t>(t2) - static_cast<uint64_t>(t1)) &
      UINT64_C(9223372036854775807));
}

void EffectDeepCompose::just_greet() {
  std::cout << std::string("hello from bigE") << '\n';
}

void EffectDeepCompose::env_with_log(const std::string &name,
                                     const std::string &value) {
  std::cout << std::string("setting env...") << '\n';
  setenv(name.c_str(), value.c_str(), 1);
  std::cout << std::string("done") << '\n';
}

void EffectDeepCompose::show_env(const std::string &name) {
  std::optional<std::string> mv = [&]() -> std::optional<std::string> {
    auto *v = std::getenv(name.c_str());
    return v ? std::optional<std::string>(v) : std::optional<std::string>();
  }();
  if (mv.has_value()) {
    const std::string &v = *mv;
    std::cout << v << '\n';
    return;
  } else {
    std::cout << std::string("not set") << '\n';
    return;
  }
}

int64_t EffectDeepCompose::maybe_time(bool measure) {
  if (measure) {
    return static_cast<int64_t>(
        std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now().time_since_epoch())
            .count());
  }
  return INT64_C(0);
}

void EffectDeepCompose::repeat_n(uint64_t n) {
  if (n <= 0) {
    return;
  }
  uint64_t n_ = n - 1;
  int64_t _x = static_cast<int64_t>(
      std::chrono::duration_cast<std::chrono::milliseconds>(
          std::chrono::steady_clock::now().time_since_epoch())
          .count());
  std::cout << std::string("tick") << '\n';
  repeat_n(n_);
}
