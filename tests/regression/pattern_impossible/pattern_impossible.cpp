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
    auto &&_sv0 = *n0;
    if (std::holds_alternative<PatternImpossible::nested::Leaf>(_sv0.v())) {
      const auto &[a] = std::get<PatternImpossible::nested::Leaf>(_sv0.v());
      auto &&_sv1 = *n1;
      if (std::holds_alternative<PatternImpossible::nested::Leaf>(_sv1.v())) {
        const auto &[b] = std::get<PatternImpossible::nested::Leaf>(_sv1.v());
        return a + b;
      } else {
        return 0;
      }
    } else {
      return 0;
    }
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
  } else {
    const auto &[n0, n1] = std::get<PatternImpossible::nested::Node>(n.v());
    auto &&_sv0 = *n0;
    if (std::holds_alternative<PatternImpossible::nested::Leaf>(_sv0.v())) {
      const auto &[x] = std::get<PatternImpossible::nested::Leaf>(_sv0.v());
      auto &&_sv1 = *n1;
      if (std::holds_alternative<PatternImpossible::nested::Leaf>(_sv1.v())) {
        return 0;
      } else {
        const auto &[n2, n3] =
            std::get<PatternImpossible::nested::Node>(_sv1.v());
        auto &&_sv2 = *n2;
        if (std::holds_alternative<PatternImpossible::nested::Leaf>(_sv2.v())) {
          const auto &[y] = std::get<PatternImpossible::nested::Leaf>(_sv2.v());
          auto &&_sv3 = *n3;
          if (std::holds_alternative<PatternImpossible::nested::Leaf>(_sv3.v())) {
            const auto &[z] =
                std::get<PatternImpossible::nested::Leaf>(_sv3.v());
            return x + y + z;
          } else {
            return 0;
          }
        } else {
          return 0;
        }
      }
    } else {
      return 0;
    }
  }
}
