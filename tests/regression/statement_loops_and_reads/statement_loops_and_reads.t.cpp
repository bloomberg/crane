// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <statement_loops_and_reads.h>

#include <iostream>

namespace {
int failures = 0;
void check(bool ok, const char *what) {
  if (!ok) {
    std::cout << "FAILED: " << what << std::endl;
    ++failures;
  }
}
} // namespace

int main() {
  using M = StatementLoopsAndReads;
  check(M::count_then_read(5) == 10, "count_then_read 5 = 10");
  check(M::count_then_read(0) == 0, "count_then_read 0 = 0");
  check(M::nested_counts(3, 4) == 12, "nested_counts 3 4 = 12");
  check(M::read_fields.first == 5, "total = 3 + 2");
  check(M::read_fields.second == 15, "total_then_reset = 3 + 2 + 10");
  if (failures == 0) {
    std::cout << "statement_loops_and_reads: all tests passed" << std::endl;
  }
  return failures;
}
