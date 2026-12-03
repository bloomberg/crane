#include "pattern_impossible.h"

uint64_t PatternImpossible::complex_match(PatternImpossible::Three x) {
  switch (x) {
  case Three::ONE: {
    return 1;
  }
  case Three::TWO: {
    return 2;
  }
  case Three::THREE: {
    return 3;
  }
  default:
    std::unreachable();
  }
}

uint64_t PatternImpossible::nested_match(const PatternImpossible::nested &n) {
  if (std::holds_alternative<PatternImpossible::nested::Leaf>(n.v())) {
    const auto &[x] = std::get<PatternImpossible::nested::Leaf>(n.v());
    return x;
  } else {
    const auto &[n0, n1] = std::get<PatternImpossible::nested::Node>(n.v());
    if (std::holds_alternative<PatternImpossible::nested::Node>(n0->v())) {
      return 0;
    }
    const auto &[a] = std::get<PatternImpossible::nested::Leaf>(n0->v());
    if (std::holds_alternative<PatternImpossible::nested::Node>(n1->v())) {
      return 0;
    }
    const auto &[b] = std::get<PatternImpossible::nested::Leaf>(n1->v());
    return a + b;
  }
}

uint64_t PatternImpossible::double_match(PatternImpossible::Three x,
                                         PatternImpossible::Three y) {
  switch (x) {
  case Three::ONE: {
    switch (y) {
    case Three::ONE: {
      return 1;
    }
    case Three::TWO: {
      return 2;
    }
    case Three::THREE: {
      return 3;
    }
    default:
      std::unreachable();
    }
    break;
  }
  case Three::TWO: {
    return 10;
  }
  case Three::THREE: {
    return 20;
  }
  default:
    std::unreachable();
  }
}

uint64_t
PatternImpossible::multi_arg_pattern(const PatternImpossible::nested &n) {
  if (std::holds_alternative<PatternImpossible::nested::Leaf>(n.v())) {
    return 0;
  }
  const auto &[n0, n1] = std::get<PatternImpossible::nested::Node>(n.v());
  if (std::holds_alternative<PatternImpossible::nested::Node>(n0->v())) {
    return 0;
  }
  const auto &[x] = std::get<PatternImpossible::nested::Leaf>(n0->v());
  if (std::holds_alternative<PatternImpossible::nested::Leaf>(n1->v())) {
    return 0;
  }
  const auto &[n2, n3] = std::get<PatternImpossible::nested::Node>(n1->v());
  if (std::holds_alternative<PatternImpossible::nested::Node>(n2->v())) {
    return 0;
  }
  const auto &[y] = std::get<PatternImpossible::nested::Leaf>(n2->v());
  if (std::holds_alternative<PatternImpossible::nested::Node>(n3->v())) {
    return 0;
  }
  const auto &[z] = std::get<PatternImpossible::nested::Leaf>(n3->v());
  return x + y + z;
}
