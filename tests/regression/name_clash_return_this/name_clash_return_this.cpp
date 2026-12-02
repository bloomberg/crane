#include "name_clash_return_this.h"

NameClashReturnThis::shape
NameClashReturnThis::maybe_transform(bool flag,
                                     const NameClashReturnThis::shape &s) {
  if (flag) {
    if (std::holds_alternative<NameClashReturnThis::shape::Circle>(s.v())) {
      const auto &[r] = std::get<NameClashReturnThis::shape::Circle>(s.v());
      return shape::square(r, r);
    } else {
      const auto &[w, h] = std::get<NameClashReturnThis::shape::Square>(s.v());
      return shape::circle(w + h);
    }
  } else {
    return s;
  }
}

NameClashReturnThis::shape
NameClashReturnThis::identity_or_double(const NameClashReturnThis::shape &s) {
  if (std::holds_alternative<NameClashReturnThis::shape::Circle>(s.v())) {
    const auto &[r] = std::get<NameClashReturnThis::shape::Circle>(s.v());
    return shape::circle(r * 2);
  } else {
    const auto &[w, h] = std::get<NameClashReturnThis::shape::Square>(s.v());
    return shape::square(w, h);
  }
}

NameClashReturnThis::shape
NameClashReturnThis::pick_shape(const NameClashReturnThis::shape &s1,
                                NameClashReturnThis::shape s2) {
  if (std::holds_alternative<NameClashReturnThis::shape::Circle>(s1.v())) {
    return s2;
  } else {
    return s1;
  }
}

uint64_t NameClashReturnThis::nested_this(const NameClashReturnThis::shape &s) {
  auto &&_sv = identity_or_double(s);
  if (std::holds_alternative<NameClashReturnThis::shape::Circle>(_sv.v())) {
    const auto &[r] = std::get<NameClashReturnThis::shape::Circle>(_sv.v());
    return r;
  } else {
    const auto &[w, h] = std::get<NameClashReturnThis::shape::Square>(_sv.v());
    return w + h;
  }
}
