// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <boxed_list_scrutinee.h>

#include <iostream>

int main() {
  int failures = 0;
  if (BoxedListScrutinee::h != 7) { std::cout << "h = " << BoxedListScrutinee::h << "\n"; ++failures; }
  if (BoxedListScrutinee::s != 15) { std::cout << "s = " << BoxedListScrutinee::s << "\n"; ++failures; }
  if (BoxedListScrutinee::head_of(2) != 2) { std::cout << "head_of\n"; ++failures; }
  if (failures == 0) std::cout << "ok\n";
  return failures;
}
