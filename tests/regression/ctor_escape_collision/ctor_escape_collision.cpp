#include "ctor_escape_collision.h"

uint64_t CtorEscapeCollision::tag(CtorEscapeCollision::Item x) {
  switch (x) {
  case Item::D_: {
    return 1;
  }
  case Item::D_0: {
    return 2;
  }
  case Item::D_P: {
    return 3;
  }
  case Item::D_P0: {
    return 4;
  }
  case Item::D_P1: {
    return 5;
  }
  case Item::D_P2: {
    return 6;
  }
  default:
    std::unreachable();
  }
}
