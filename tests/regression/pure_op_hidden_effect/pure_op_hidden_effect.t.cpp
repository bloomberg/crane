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
  auto expect_nat = [&](const char *what, uint64_t got, uint64_t want,
                        const std::vector<uint64_t> &calls) {
    if (got != want || probe_nat_calls != calls) {
      std::cout << what << ": got " << got << ", calls";
      for (auto value : probe_nat_calls) std::cout << ' ' << value;
      std::cout << '\n';
      ++failures;
    }
    probe_nat_calls.clear();
  };
  using T = PureOpHiddenEffect;
  expect_nat("repeated_divisor", T::repeated_divisor(11, 3), 2, {11, 3});
  expect_nat("zero divisor", T::repeated_divisor(11, 0), 11, {11, 0});
  expect_nat("discarded_numerator", T::discarded_numerator(11), 0, {11});
  expect_nat("branch taken", T::branch_local(true, 11, 3), 2, {11, 3});
  expect_nat("branch skipped", T::branch_local(false, 11, 3), 11, {11});
  if (failures == 0) std::cout << "ok\n";
  return failures;
}
