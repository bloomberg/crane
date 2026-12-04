#include <file_module_named_like_inductive.h>

#include <cassert>

int main() {
  using M = FileModuleNamedLikeInductive;
  assert(M::m == 3);
  assert(M::n == 13);
  return 0;
}
