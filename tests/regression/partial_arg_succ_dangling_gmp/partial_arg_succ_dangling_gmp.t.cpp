#include <partial_arg_succ_dangling_gmp.h>

#include <cassert>

int main() {
  assert(PartialArgSuccDanglingGmp::t == 5);
  assert(PartialArgSuccDanglingGmp::use(mpz_class(1000)) == mpz_class(1001));
  return 0;
}
