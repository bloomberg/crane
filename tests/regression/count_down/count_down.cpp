#include "count_down.h"

void CountDown::count_down(uint64_t n) {
  while (n != 0) {
    std::cout << "tick" << '\n';
    --n;
  }
}

void CountDown::two_prints(uint64_t n) {
  while (n != 0) {
    std::cout << ("step " + std::to_string(n)).substr(0, 16777211) << '\n';
    std::cout << "---" << '\n';
    --n;
  }
}

void CountDown::echo_loop(uint64_t n) {
  while (n != 0) {
    std::string line;
    std::getline(std::cin, line);
    std::cout << ("echo: " + line).substr(0, 16777211) << '\n';
    --n;
  }
}

void CountDown::announce(uint64_t n) {
  while (n != 0) {
    std::cout << ("counting " + std::to_string(n)).substr(0, 16777211) << '\n';
    --n;
  }
  std::cout << "done" << '\n';
}

void CountDown::repeat_msg(uint64_t n, const std::string &msg) {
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
  while (true) {
    std::string line;
    std::getline(std::cin, line);
    if (string_eq(std::string_view{line}, std::string_view("stop"))) {
      return;
    }
    std::cout << "tick" << '\n';
  }
}

void CountDown::co_two_prints() {
  while (true) {
    std::string line;
    std::getline(std::cin, line);
    if (string_eq(std::string_view{line}, std::string_view("stop"))) {
      return;
    }
    std::cout << ("got: " + line).substr(0, 16777211) << '\n';
    std::cout << "---" << '\n';
  }
}

void CountDown::co_echo_loop() {
  while (true) {
    std::string line;
    std::getline(std::cin, line);
    if (string_eq(std::string_view{line}, std::string_view("quit"))) {
      return;
    }
    std::cout << ("echo: " + line).substr(0, 16777211) << '\n';
  }
}

void CountDown::co_announce(uint64_t round) {
  while (true) {
    std::string line;
    std::getline(std::cin, line);
    if (string_eq(std::string_view{line}, std::string_view("stop"))) {
      std::cout << "done" << '\n';
      return;
    }
    std::cout << ("round " + std::to_string(round)).substr(0, 16777211) << '\n';
    ++round;
  }
}

void CountDown::co_repeat(const std::string &msg) {
  while (true) {
    std::string line;
    std::getline(std::cin, line);
    if (string_eq(std::string_view{line}, std::string_view("stop"))) {
      return;
    }
    std::cout << msg << '\n';
  }
}
