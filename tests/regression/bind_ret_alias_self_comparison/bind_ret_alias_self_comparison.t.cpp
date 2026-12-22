#include <bind_ret_alias_self_comparison.h>

#include <cassert>

int main() {
  assert(BindRetAliasSelfComparison::t() == 1u);
  return 0;
}
