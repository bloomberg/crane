#include "local_fix_polymorphic_recursion.h"

uint64_t LocalFixPolymorphicRecursion::run(uint64_t k, uint64_t n) {
  const crane::fn<uint64_t(crane::obj)> &_lc1_h = crane_erase_fn<uint64_t>(
      [](const List<uint64_t> &_x) { return _x.length(); });
  crane::obj _lc1_y = List<uint64_t>::cons(
      UINT64_C(1),
      List<uint64_t>::cons(
          UINT64_C(2),
          List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil())));
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  crane::obj _lc1_loop_y = _lc1_y;
  crane::fn<uint64_t(crane::obj)> _lc1_loop_h = _lc1_h;
  while (true) {
    if (n <= 0) {
      return _lc1_loop_h(_lc1_loop_y);
    }
    uint64_t m = n - 1;
    n = m;
    _lc1_loop_y = true;
    _lc1_loop_h = crane_erase_fn<uint64_t>([=](bool b) {
      if (b) {
        return 10 + k;
      }
      return UINT64_C(20);
    });
  }
}
