// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <rank2_handler_monad_tparam.h>

#include <iostream>

int main() {
  if (Rank2HandlerMonadTparam::read_ticks != 3) {
    std::cout << "read_ticks: " << Rank2HandlerMonadTparam::read_ticks << "\n";
    return 1;
  }
  std::cout << "ok\n";
  return 0;
}
