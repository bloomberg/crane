#include <type_indexed_inductive_probe.h>

#include <cassert>
#include <iostream>

int main() {
  // WIP: matching a type-indexed inductive at a concrete index should
  // recover the erased crane::obj payload via crane::any_cast<Bool_>.
  // Currently fails to compile: the generated match returns d_a (crane::obj)
  // directly as Bool_ without a cast.
  auto s = TypeIndexedInductiveProbe::sample;
  std::cout << "sample = " << (s == Bool_::TRUE_ ? "true" : "false")
            << std::endl;
  assert(s == Bool_::TRUE_);

  return 0;
}
