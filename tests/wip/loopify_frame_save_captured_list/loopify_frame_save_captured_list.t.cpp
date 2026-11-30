// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "loopify_frame_save_captured_list.h"

#include <iostream>

int main() {
  if (LoopifyFrameSaveCapturedList::outer_sum(3) != 12) {
    std::cout << "loopify_frame_save_captured_list: wrong sum" << std::endl;
    return 1;
  }
  std::cout << "All loopify_frame_save_captured_list tests passed!" << std::endl;
  return 0;
}
