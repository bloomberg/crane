#include <functor_alias_arrow_fold_acc.h>

#include <cassert>

int main() {
  assert(FunctorAliasArrowFoldAcc::r == 7u);
  assert(FunctorAliasArrowFoldAcc::r2 == 7u);
  return 0;
}
