// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <monadic_arg_effect.h>

#include <iostream>
#include <sstream>
#include <string>

// What [run] prints.
template <typename F> static std::string printed(F run) {
  std::ostringstream out;
  std::streambuf *saved = std::cout.rdbuf(out.rdbuf());
  run();
  std::cout.rdbuf(saved);
  return out.str();
}

int main() {
  int failures = 0;
  std::string log;
  auto f = [&](int64_t n) -> int64_t {
    log += std::to_string(n) + ";";
    return n;
  };
  auto expect = [&](const char *what, int64_t got, int64_t want, const std::string &out, const std::string &want_out) {
    if (got != want || out != want_out) {
      std::cout << what << ": " << got << ", printed \"" << out << "\"\n";
      ++failures;
    }
  };
  int64_t r = 0;
  std::string out = printed([&] { r = MonadicArgEffect::bound(5); });
  expect("bound", r, 5, out, "tick\n");
  out = printed([&] { r = MonadicArgEffect::ordered(5); });
  expect("ordered", r, 1, out, "tick\ntick\n");
  r = MonadicArgEffect::bound_hof(f, 5);
  expect("bound_hof", r, 5, log, "5;");
  log.clear();
  r = MonadicArgEffect::ordered_hof(f, 5);
  expect("ordered_hof", r, 1, log, "5;6;");
  if (failures == 0) std::cout << "ok\n";
  return failures;
}
