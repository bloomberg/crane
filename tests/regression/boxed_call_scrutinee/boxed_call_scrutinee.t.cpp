// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <boxed_call_scrutinee.h>

#include <cstdint>
#include <iostream>

int main() {
  using B = BoxedCallScrutinee;
  int failures = 0;
  auto check = [&](const char *name, uint64_t got, uint64_t want) {
    if (got != want) {
      std::cout << name << " = " << got << ", expected " << want << "\n";
      ++failures;
    }
  };
  check("p", B::p, 10);
  check("l", B::l, 2);
  check("m", B::m, 9);
  if (failures == 0) std::cout << "ok\n";
  return failures;
}
