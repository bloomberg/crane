#include "count_down.h"

void CountDown::count_down(uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    std::cout << std::string("tick") << '\n';
    --n;
  }
}

void CountDown::two_prints(uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    std::cout <<
    (std::string("step ") + std::to_string(n)).substr(0, 16777211) << '\n';
    std::cout << std::string("---") << '\n';
    --n;
  }
}

void CountDown::echo_loop(uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    std::string line;
    std::getline(std::cin, line);
    std::cout << (std::string("echo: ") + line).substr(0, 16777211) << '\n';
    --n;
  }
}

void CountDown::announce(uint64_t n) {
  // Tail recursion as a loop.
  while (n != 0) {
    std::cout <<
    (std::string("counting ") + std::to_string(n)).substr(0, 16777211) << '\n';
    --n;
  }
  std::cout << std::string("done") << '\n';
}

void CountDown::repeat_msg(uint64_t n, const std::string &msg) {
  // Tail recursion as a loop.
  while (n != 0) {
    std::cout << msg << '\n';
    --n;
  }
}

void CountDown::run_fixpoint() {
  count_down(3);
  two_prints(3);
  echo_loop(0);
  announce(2);
  repeat_msg(2, "hello");
}

bool CountDown::string_eq(std::string_view s1, std::string_view s2) {
  switch (static_cast<Comparison>((s1 < s2) + 2 * (s1 > s2))) {
  case Comparison::EQ: {
    return true;
  }
  default: {
    return false;
  }
  }
}

void CountDown::co_count_down() {
  // Tail recursion as a loop.
  while (true) {
    std::string line;
    std::getline(std::cin, line);
    if (string_eq(std::string_view{line}, std::string_view("stop"))) {
      return;
    }
    std::cout << std::string("tick") << '\n';
  }
}

void CountDown::co_two_prints() {
  // Tail recursion as a loop.
  while (true) {
    std::string line;
    std::getline(std::cin, line);
    if (string_eq(std::string_view{line}, std::string_view("stop"))) {
      return;
    }
    std::cout << (std::string("got: ") + line).substr(0, 16777211) << '\n';
    std::cout << std::string("---") << '\n';
  }
}

void CountDown::co_echo_loop() {
  // Tail recursion as a loop.
  while (true) {
    std::string line;
    std::getline(std::cin, line);
    if (string_eq(std::string_view{line}, std::string_view("quit"))) {
      return;
    }
    std::cout << (std::string("echo: ") + line).substr(0, 16777211) << '\n';
  }
}

void CountDown::co_announce(uint64_t round) {
  // Tail recursion as a loop.
  while (true) {
    std::string line;
    std::getline(std::cin, line);
    if (string_eq(std::string_view{line}, std::string_view("stop"))) {
      std::cout << std::string("done") << '\n';
      return;
    }
    std::cout <<
    (std::string("round ") + std::to_string(round)).substr(0, 16777211) << '\n';
    ++round;
  }
}

void CountDown::co_repeat(const std::string &msg) {
  // Tail recursion as a loop.
  while (true) {
    std::string line;
    std::getline(std::cin, line);
    if (string_eq(std::string_view{line}, std::string_view("stop"))) {
      return;
    }
    std::cout << msg << '\n';
  }
}
