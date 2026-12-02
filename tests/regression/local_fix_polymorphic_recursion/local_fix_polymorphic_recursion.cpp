#include "local_fix_polymorphic_recursion.h"

uint64_t LocalFixPolymorphicRecursion::run(uint64_t k, uint64_t n) {
  const crane::fn<uint64_t(crane::obj)> &h = crane_erase_fn<uint64_t>(
      [](const List<uint64_t> &_x) { return _x.length(); });
  crane::obj y = List<uint64_t>::cons(
      UINT64_C(1),
      List<uint64_t>::cons(
          UINT64_C(2),
          List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil())));
  // Tail recursion as a loop.
  crane::obj cur_y = y;
  crane::fn<uint64_t(crane::obj)> cur_h = h;
  while (n != 0) {
    --n;
    cur_y = true;
    cur_h = crane_erase_fn<uint64_t>([=](bool b) {
      if (b) {
        return 10 + k;
      }
      return UINT64_C(20);
    });
  }
  return cur_h(cur_y);
}
