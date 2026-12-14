#include <typefix_tuple_match_obj.h>
#include <cassert>
#include <iostream>
int main() {
  assert(TypefixTupleMatchObj::test == 7);
  std::cout << "All typefix_tuple_match_obj tests passed!" << std::endl;
  return 0;
}
