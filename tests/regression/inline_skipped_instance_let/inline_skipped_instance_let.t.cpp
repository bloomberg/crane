// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <inline_skipped_instance_let.h>

#include <cassert>
#include <iostream>

int main() {
  assert(InlineSkippedInstanceLet::increment(4) == 5);
  std::cout << "All inline_skipped_instance_let tests passed!\n";
  return 0;
}
