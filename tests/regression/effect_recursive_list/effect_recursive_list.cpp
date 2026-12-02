#include "effect_recursive_list.h"

List<std::string> EffectRecursiveList::read_n_lines(uint64_t n) {
  if (n == 0) {
    return List<std::string>::nil();
  }
  uint64_t n_ = n - 1;
  std::string line;
  std::getline(std::cin, line);
  return List<std::string>::cons(std::move(line), read_n_lines(n_));
}

std::string EffectRecursiveList::fold_effect(const List<std::string> &xs,
                                             const std::string &acc) {
  if (std::holds_alternative<List<std::string>::Nil>(xs.v())) {
    return acc;
  } else {
    const auto &[x, xs_] = std::get<List<std::string>::Cons>(xs.v());
    std::cout << x << '\n';
    return fold_effect(
        *xs_,
        (acc + (std::string(" ") + x).substr(0, 16777211)).substr(0, 16777211));
  }
}

uint64_t EffectRecursiveList::store_lines(const std::string &prefix,
                                          uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  std::string line;
  std::getline(std::cin, line);
  setenv(prefix.c_str(), line.c_str(), 1);
  uint64_t rest = store_lines(prefix, n_);
  return rest + 1;
}

List<std::optional<std::string>>
EffectRecursiveList::collect_envs(const List<std::string> &names) {
  if (std::holds_alternative<List<std::string>::Nil>(names.v())) {
    return List<std::optional<std::string>>::nil();
  } else {
    const auto &[name, rest] = std::get<List<std::string>::Cons>(names.v());
    std::optional<std::string> val = [&]() -> std::optional<std::string> {
      auto *v = std::getenv(name.c_str());
      return v ? std::optional<std::string>(v) : std::optional<std::string>();
    }();
    return List<std::optional<std::string>>::cons(std::move(val),
                                                  collect_envs(*rest));
  }
}

List<std::string>
EffectRecursiveList::read_and_prepend(const List<std::string> &xs) {
  std::string line;
  std::getline(std::cin, line);
  return List<std::string>::cons(std::move(line), xs);
}
