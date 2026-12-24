#include <identity_family_argument.h>

#include <cassert>

int main() {
  assert(IdentityFamilyArgument::t1 == 7u);
  assert(IdentityFamilyArgument::t2 == 9u);
  assert(IdentityFamilyArgument::t3 == 5u);
  return 0;
}
