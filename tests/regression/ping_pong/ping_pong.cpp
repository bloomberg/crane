#include "ping_pong.h"

bool PingPong::string_eq(std::string_view s1, std::string_view s2) {
  switch (static_cast<Comparison>((s1 < s2) + 2 * (s1 > s2))) {
  case Comparison::EQ: {
    return true;
  }
  default: {
    return false;
  }
  }
}

void PingPong::run_game(uint64_t round) {
  while (true) {
    std::cout << "ping" << '\n';
    std::string response;
    std::getline(std::cin, response);
    if (string_eq(std::string_view{response}, std::string_view("pong"))) {
      std::cout <<
      ("  (round " +
       (std::to_string(round) + " complete)").substr(0, 16777211))
          .substr(0, 16777211) <<
      '\n';
      ++round;
    } else {
      std::cout <<
      ("You said '" +
       (response + "' \342\200\224 game over!").substr(0, 16777211))
          .substr(0, 16777211) <<
      '\n';
      return;
    }
  }
}

void PingPong::play() { run_game(1); }
