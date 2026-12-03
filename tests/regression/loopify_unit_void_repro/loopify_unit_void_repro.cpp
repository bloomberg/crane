#include "loopify_unit_void_repro.h"

void LoopifyUnitVoidRepro::loop(uint64_t x, uint64_t y,
                                const List<bool> &cells) {
  const List<bool> *cur_cells = &cells;
  while (const auto *c = std::get_if<List<bool>::Cons>(&cur_cells->v())) {
    const auto &[revealed, rest] = *c;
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

int32_t LoopifyUnitVoidRepro::run() {
  loop(0, 0,
       List<bool>::cons(true, List<bool>::cons(false, List<bool>::nil())));
  return 0;
}
