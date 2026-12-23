#include "itree_effects.h"

void ITreeEffects::greet() {
  std::cout << std::string("What is your name?") << '\n';
  std::string name;
  std::getline(std::cin, name);
  std::cout << name << '\n';
}

uint64_t ITreeEffects::roll_dice(uint64_t sides) {
  uint64_t n = std::rand() % sides;
  return n + 1;
}

void ITreeEffects::timed_greeting() {
  uint64_t t = static_cast<unsigned int>(std::time(nullptr));
  std::cout << [&]() -> std::string {
    if (t <= 43200) {
      return "Good morning";
    }
    return "Good afternoon";
  }() << '\n';
}

void ITreeEffects::echo_loop(uint64_t n) {
  [](uint64_t _crane_n, auto _crane_f, auto _crane_seed) {
    crane::fn<void(std::monostate)> _crane_acc = std::move(_crane_seed);
    for (uint64_t _crane_i = 0; _crane_i < _crane_n; _crane_i++) {
      _crane_acc = _crane_f(std::move(_crane_acc));
    }
    return _crane_acc;
  }(
      n,
      [](crane::fn<void(std::monostate)> acc) {
        return [=, acc = std::move(acc)](std::monostate) {
          std::string line;
          std::getline(std::cin, line);
          std::cout << line << '\n';
          acc(std::monostate{});
          return std::monostate{};
        };
      },
      crane::fn<std::monostate(std::monostate)>(
          [](std::monostate) { return std::monostate{}; }))(std::monostate{});
}
