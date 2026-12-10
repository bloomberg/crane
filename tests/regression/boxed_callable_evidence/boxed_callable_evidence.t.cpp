// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <boxed_callable_evidence.h>

int main() {
  if (BoxedCallableEvidence::direct != 5) return 1;
  if (BoxedCallableEvidence::via_let != 11) return 2;
  if (BoxedCallableEvidence::via_field != 56) return 3;
  if (BoxedCallableEvidence::passed_direct != 5) return 4;
  if (BoxedCallableEvidence::passed_via_let != 11) return 5;
  if (BoxedCallableEvidence::passed_via_field != 56) return 6;
  return 0;
}
