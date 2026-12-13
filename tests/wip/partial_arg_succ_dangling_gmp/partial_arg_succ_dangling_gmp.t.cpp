#include <partial_arg_succ_dangling_gmp.h>

#include <cassert>

int main() {
  assert(PartialArgSuccDanglingGmp::t == 5);
  assert(PartialArgSuccDanglingGmp::use(mpz_class("100000000000000000000")) ==
         mpz_class("100000000000000000001"));
  return 0;
}
