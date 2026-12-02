#include "effect_cross_module.h"

void EffectCrossModule::Inner::greet(const std::string &name) {
  std::cout << (std::string("Hello, ") + name).substr(0, 16777211) << '\n';
}

std::string EffectCrossModule::Inner::ask_name() {
  std::cout << std::string("What is your name?") << '\n';
  return []() -> std::string {
    std::string _r;
    std::getline(std::cin, _r);
    return _r;
  }();
}

void EffectCrossModule::test_greet() { Inner::greet("world"); }

std::string EffectCrossModule::test_ask_name() { return Inner::ask_name(); }

int64_t EffectCrossModule::test_with_greeting() {
  return Inner::with_greeting<int64_t>([](const std::string &name) {
    return static_cast<int64_t>(std::string_view{name}.size());
  });
}

void EffectCrossModule::greet_all(const List<std::string> &names) {
  if (std::holds_alternative<List<std::string>::Nil>(names.v())) {
    return;
  } else {
    const auto &[name, rest] = std::get<List<std::string>::Cons>(names.v());
    Inner::greet(name);
    greet_all(*rest);
  }
}

std::string EffectCrossModule::combined_io_op() {
  std::string name = Inner::ask_name();
  [&]() {
    std::ofstream file(std::string("last_name.txt"));
    file << name;
  }();
  return name;
}
