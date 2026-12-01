// Regression: a method of a record generic in an ST.Refs before the record calls
// another method of it: the record is the receiver, the key the argument.
#include <method_receiver_after_refs.h>

#include <cassert>
#include <cstdint>
#include <iostream>

int main() {
  using Tab = MethodReceiverAfterRefs::Tab<uint64_t>;
  Tab t = Tab::make<uint64_t>([](uint64_t k) { return k + 1; });
  t.bump(2);
  t.bump(3);
  assert(t.count() == 7);
  std::cout << "method_receiver_after_refs: ok" << std::endl;
  return 0;
}
