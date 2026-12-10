// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <repeat_extraction_supply.h>

int main() {
  if (RepeatExtractionSupply::five != 5) return 1;
  if (RepeatExtractionSupply::chosen != 2) return 2;
  if (RepeatExtractionSupply::pick(true, 7, 9) != 7) return 3;
  return 0;
}
