// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
#include <value_section_param_before_instance.h>

#include <cstdint>
#include <iostream>

int main() {
  using V = ValueSectionParamBeforeInstance;
  int failures = 0;
  auto check = [&](const char *name, uint64_t got, uint64_t want) {
    if (got != want) {
      std::cout << name << " = " << got << ", expected " << want << "\n";
      ++failures;
    }
  };
  check("m_nat", V::m_nat, 5);
  check("m_list", V::m_list, 6);
  check("m2_nat", V::m2_nat, 21);
  check("m2_list", V::m2_list, 4);
  if (failures == 0) std::cout << "ok\n";
  return failures;
}
