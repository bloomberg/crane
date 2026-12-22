#include <method_poly_result_matched_as_list.h>

#include <cassert>

int main() {
  assert(MethodPolyResultMatchedAsList::t_length == 2u);
  assert(MethodPolyResultMatchedAsList::t_first == 1u);
  assert(MethodPolyResultMatchedAsList::t_in_function == 7u);
  return 0;
}
