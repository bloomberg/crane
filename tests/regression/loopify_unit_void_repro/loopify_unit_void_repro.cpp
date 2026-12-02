#include "loopify_unit_void_repro.h"

void LoopifyUnitVoidRepro::loop(uint64_t x, uint64_t y,
                                const List<bool> &cells) {
  // Tail recursion as a loop.
  const List<bool> *cur_cells = &cells;
  while (true) {
    if (std::holds_alternative<List<bool>::Nil>(cur_cells->v())) {
      return;
    } else {
      const auto &[revealed, rest] = std::get<List<bool>::Cons>(cur_cells->v());
      {
        if (revealed) {
          ((void)x, (void)y);
        } else {
          ((void)x, (void)y);
        }
      }
      cur_cells = rest.get();
      x = x + cell_size;
    }
  }
}

int32_t LoopifyUnitVoidRepro::run() {
  loop(0, 0,
       List<bool>::cons(true, List<bool>::cons(false, List<bool>::nil())));
  return 0;
}
