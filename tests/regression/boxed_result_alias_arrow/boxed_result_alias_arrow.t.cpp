// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <boxed_result_alias_arrow.h>

#include <cstdint>
#include <iostream>

int main() {
  using B = BoxedResultAliasArrow;
  int failures = 0;
  if (B::applied_both != 5) {
    std::cout << "applied_both = " << B::applied_both << "\n";
    ++failures;
  }
  if (B::applied_flag != true) {
    std::cout << "applied_flag is false\n";
    ++failures;
  }
  if (failures == 0) std::cout << "ok\n";
  return failures;
}
