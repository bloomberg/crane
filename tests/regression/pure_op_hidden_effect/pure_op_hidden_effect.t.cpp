// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <pure_op_hidden_effect.h>

#include <iostream>

int main() {
  int failures = 0;
  auto expect = [&](const char *what, int64_t got, int ticks) {
    if (got != 5 || probe_ticks != ticks) {
      std::cout << what << ": " << got << ", " << probe_ticks << " ticks\n";
      ++failures;
    }
    probe_ticks = 0;
  };
  expect("let_arg", PureOpHiddenEffect::let_arg(5), 1);
  expect("match_arg", PureOpHiddenEffect::match_arg(true, 5), 1);
  expect("direct_arg", PureOpHiddenEffect::direct_arg(5), 1);
  if (failures == 0) std::cout << "ok\n";
  return failures;
}
