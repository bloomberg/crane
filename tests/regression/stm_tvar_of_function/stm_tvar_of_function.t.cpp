// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <stm_tvar_of_function.h>
#include <cassert>

int main() {
  assert(STMTvarOfFunction::created() == 1);
  assert(STMTvarOfFunction::written() == 3);
  return 0;
}
