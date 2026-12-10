// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include "BoxedProducer.h"
#include "SepExtBoxedCallable.h"

int main() {
  if (SepExtBoxedCallable::direct != 5) return 1;
  if (SepExtBoxedCallable::passed_via_let != 11) return 2;
  if (SepExtBoxedCallable::passed_via_field != 56) return 3;
  return 0;
}
