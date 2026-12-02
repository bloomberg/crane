#include "factory_hides_field_type.h"

uint64_t FactoryHidesFieldType::area(const FactoryHidesFieldType::shape &s) {
  if (std::holds_alternative<FactoryHidesFieldType::shape::Pt>(s.v())) {
    const auto &[p] = std::get<FactoryHidesFieldType::shape::Pt>(s.v());
    return p.px * p.py;
  } else {
    const auto &[p] = std::get<FactoryHidesFieldType::shape::Tag>(s.v());
    return p.px;
  }
}
