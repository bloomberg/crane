#include "nested_mod.h"

uint64_t
NestedMod::Outer::Inner::area(const NestedMod::Outer::Inner::shape &s) {
  if (std::holds_alternative<typename NestedMod::Outer::Inner::shape::Circle>(
          s.v())) {
    const auto &[a0] =
        std::get<typename NestedMod::Outer::Inner::shape::Circle>(s.v());
    return a0 * a0 * 3;
  } else if (
      std::holds_alternative<typename NestedMod::Outer::Inner::shape::Square>(
          s.v())) {
    const auto &[a0] =
        std::get<typename NestedMod::Outer::Inner::shape::Square>(s.v());
    return a0 * a0;
  } else {
    const auto &[a0, a1, _] =
        std::get<typename NestedMod::Outer::Inner::shape::Triangle>(s.v());
    return a0 * a1 / 2;
  }
}

uint64_t
NestedMod::Outer::shape_with_color(const NestedMod::Outer::Inner::shape &s,
                                   NestedMod::Outer::Color c) {
  switch (c) {
  case Color::RED: {
    return Inner::area(s) + 100;
  }
  case Color::GREEN: {
    return Inner::area(s) + 200;
  }
  case Color::BLUE: {
    return Inner::area(s) + 300;
  }
  default:
    std::unreachable();
  }
}

uint64_t NestedMod::Outer::color_code(NestedMod::Outer::Color c) {
  switch (c) {
  case Color::RED: {
    return 1;
  }
  case Color::GREEN: {
    return 2;
  }
  case Color::BLUE: {
    return 3;
  }
  default:
    std::unreachable();
  }
}
