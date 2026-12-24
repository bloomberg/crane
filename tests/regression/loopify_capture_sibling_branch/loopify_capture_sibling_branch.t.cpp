// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <loopify_capture_sibling_branch.h>
#include <iostream>

int main() {
  using M = LoopifyCaptureSiblingBranch;
  int failed = 0;
  auto check = [&](const char *what, bool ok) {
    if (!ok) {
      std::cout << "FAILED: " << what << '\n';
      ++failed;
    }
  };
  check("adopted_keeps", M::adopted_keeps);
  check("adopted_drops", !M::adopted_drops);
  check("adopted_nested", !M::adopted_nested);
  check("separate_deep", M::separate_deep == 46);
  check("separate_flat", M::separate_flat == 4);
  check("shadowed_sum", M::shadowed_sum == 24);
  return failed;
}
