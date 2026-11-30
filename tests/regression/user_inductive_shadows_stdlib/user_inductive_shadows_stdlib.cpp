#include "user_inductive_shadows_stdlib.h"

uint64_t
UserInductiveShadowsStdlib::mine(UserInductiveShadowsStdlib::Comparison c) {
  switch (c) {
  case Comparison::LT_: {
    return 0;
  }
  case Comparison::EQ_: {
    return 1;
  }
  case Comparison::GT_: {
    return 2;
  }
  default:
    std::unreachable();
  }
}

uint64_t UserInductiveShadowsStdlib::theirs(uint64_t a, uint64_t b) {
  switch ((a < b ? ::Comparison::LT
                 : (b < a ? ::Comparison::GT : ::Comparison::EQ))) {
  case ::Comparison::EQ: {
    return 1;
  }
  case ::Comparison::LT: {
    return 0;
  }
  case ::Comparison::GT: {
    return 2;
  }
  default:
    std::unreachable();
  }
}

::Comparison UserInductiveShadowsStdlib::theirs_cmp(uint64_t a, uint64_t b) {
  if (a == b) {
    return ::Comparison::EQ;
  }
  return ::Comparison::LT;
}
