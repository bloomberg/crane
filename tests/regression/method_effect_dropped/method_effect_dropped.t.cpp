// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <method_effect_dropped.h>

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
  auto c = MethodEffectDropped::Counter::counter::make(3);
  auto expect = [&](const char *what, const std::string &got, const std::string &want) {
    if (got != want) {
      std::cout << what << ": printed \"" << got << "\"\n";
      ++failures;
    }
  };
  expect("unused_method", printed([&] { MethodEffectDropped::unused_method(c); }), "method\n");
  expect("unused_plain", printed([&] { MethodEffectDropped::unused_plain(c); }), "plain\n");
  uint64_t d = 1;
  expect("ordered", printed([&] { d = MethodEffectDropped::ordered(c); }), "first\nsecond\n");
  if (d != 0) {
    std::cout << "ordered: " << d << "\n";
    ++failures;
  }
  if (failures == 0) std::cout << "ok\n";
  return failures;
}
