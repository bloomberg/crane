#include <id_any_cast_flat_fn.h>
#include <crane_fn.h>

#include <cassert>
#include <iostream>

int main() {
  std::cout << "result = " << IdAnyCastFlatFn::result << std::endl;
  assert(IdAnyCastFlatFn::result == 2);

  // Whole-box storage takes one erased argument at a time, even when the
  // destination takes two erased arguments in a single call.
  const crane::obj boxed(crane_erase_fn([](int left, int right) {
    return 10 * left + right;
  }));
  using Flat_erased = crane::fn<crane::obj(crane::obj, crane::obj)>;
  const auto recovered = crane_any_cast<Flat_erased>(boxed);
  assert(crane::any_cast<int>(recovered(crane::obj(4), crane::obj(2))) == 42);
  return 0;
}
