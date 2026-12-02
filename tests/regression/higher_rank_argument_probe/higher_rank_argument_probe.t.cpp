#include <higher_rank_argument_probe.h>

#include <cassert>
#include <iostream>

int main() {
  // This test reproduces a bug where a higher-rank function argument
  //   f : forall A : Type, A -> A
  // is extracted as a lambda returning crane::obj, but the call site returns
  // that crane::obj directly from a function whose C++ return type is concrete
  // (Bool_), causing a compile error:
  //   no viable conversion from returned value of type 'crane::obj'
  //   to function return type 'Bool_'
  //
  // If this compiles and runs, the bug is fixed.
  auto r = HigherRankArgumentProbe::sample;
  // call_poly f = f bool true, with f = identity, so result is true
  std::cout << "sample = " << (r == Bool_::TRUE_ ? "true" : "false") << std::endl;
  assert(r == Bool_::TRUE_);

  return 0;
}
