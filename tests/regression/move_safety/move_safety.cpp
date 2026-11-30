#include "move_safety.h"

MoveSafety::fn_box MoveSafety::make_box(MoveSafety::tree t) {
  return fn_box::box([=, t = std::move(t)](uint64_t _x0) -> uint64_t {
    return t.sum_values(_x0);
  });
}
