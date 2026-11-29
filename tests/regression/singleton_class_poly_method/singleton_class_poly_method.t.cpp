// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <singleton_class_poly_method.h>

#include <iostream>

int main() {
  int failures = 0;
  auto t = SingletonClassPolyMethod::picked_true;
  auto f = SingletonClassPolyMethod::picked_false;
  if (!t.has_value()) {
    std::cout << "picked_true is empty\n";
    ++failures;
  }
  if (f.has_value()) {
    std::cout << "picked_false holds a value\n";
    ++failures;
  }
  if (failures == 0) std::cout << "ok\n";
  return failures;
}
