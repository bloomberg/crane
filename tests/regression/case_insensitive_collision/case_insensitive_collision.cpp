#include "case_insensitive_collision.h"

uint64_t CaseInsensitiveCollision::Bar0(CaseInsensitiveCollision::Bar b) {
  switch (b) {
  case Bar::B1: {
    return 3;
  }
  case Bar::B2: {
    return 4;
  }
  default:
    std::unreachable();
  }
}
