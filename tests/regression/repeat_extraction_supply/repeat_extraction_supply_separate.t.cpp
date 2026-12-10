// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <RepeatExtractionSupply.h>

int main() {
  using RepeatExtractionSupply::RepeatExtractionSupply;
  if (RepeatExtractionSupply::chosen() != 2) return 1;
  if (RepeatExtractionSupply::five() != 5) return 2;
  return 0;
}
