#include "recursive_monadic.h"

uint64_t RecursiveMonadic::countdown(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  std::cout << std::string("tick") << '\n';
  return countdown(n_);
}

uint64_t RecursiveMonadic::sum_list(const List<uint64_t> &xs) {
  if (std::holds_alternative<List<uint64_t>::Nil>(xs.v())) {
    return 0;
  } else {
    const auto &[x, rest] = std::get<List<uint64_t>::Cons>(xs.v());
    std::cout << std::string("adding") << '\n';
    uint64_t s = sum_list(*rest);
    return x + s;
  }
}

List<int64_t> RecursiveMonadic::collect_lengths(const List<std::string> &xs) {
  if (std::holds_alternative<List<std::string>::Nil>(xs.v())) {
    return List<int64_t>::nil();
  } else {
    const auto &[s, rest] = std::get<List<std::string>::Cons>(xs.v());
    std::cout << s << '\n';
    return List<int64_t>::cons(static_cast<int64_t>(std::string_view{s}.size()),
                               collect_lengths(*rest));
  }
}

uint64_t RecursiveMonadic::repeat_action(uint64_t n, const std::string &msg) {
  if (n == 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  std::cout << msg << '\n';
  uint64_t r = repeat_action(n_, msg);
  return r + 1;
}

List<std::string> RecursiveMonadic::read_n_lines(uint64_t n) {
  if (n == 0) {
    return List<std::string>::nil();
  }
  uint64_t n_ = n - 1;
  std::string line;
  std::getline(std::cin, line);
  return List<std::string>::cons(std::move(line), read_n_lines(n_));
}

std::string RecursiveMonadic::even_action(uint64_t n) {
  if (n == 0) {
    return "even";
  }
  uint64_t n_ = n - 1;
  std::cout << std::string("e") << '\n';
  return odd_action(n_);
}

std::string RecursiveMonadic::odd_action(uint64_t n) {
  if (n == 0) {
    return "odd";
  }
  uint64_t n_ = n - 1;
  std::cout << std::string("o") << '\n';
  return even_action(n_);
}
