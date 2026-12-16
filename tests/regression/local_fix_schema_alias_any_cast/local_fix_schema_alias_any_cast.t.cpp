#include <local_fix_schema_alias_any_cast.h>

#include <cassert>
#include <iostream>

int main() {
  List<bool> r = LocalFixSchemaAliasAnyCast::not_null(LocalFixSchemaAliasAnyCast::sample);
  const auto &[b0, t0] = std::get<List<bool>::Cons>(r.v());
  assert(b0 == false);
  const auto &[b1, t1] = std::get<List<bool>::Cons>(t0->v());
  assert(b1 == true);
  assert(std::holds_alternative<List<bool>::Nil>(t1->v()));
  std::cout << "All local_fix_schema_alias_any_cast tests passed!" << std::endl;
  return 0;
}
