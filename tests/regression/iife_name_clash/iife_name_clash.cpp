#include "iife_name_clash.h"

uint64_t IifeNameClash::double_get(const IifeNameClash::wrapper &w1,
                                   const IifeNameClash::wrapper &w2) {
  uint64_t x;
  if (std::holds_alternative<IifeNameClash::wrapper::Empty>(w1.v())) {
    x = 0;
  } else {
    const auto &[n] = std::get<IifeNameClash::wrapper::Wrap>(w1.v());
    x = n;
  }
  uint64_t y;
  if (std::holds_alternative<IifeNameClash::wrapper::Empty>(w2.v())) {
    y = 0;
  } else {
    const auto &[n] = std::get<IifeNameClash::wrapper::Wrap>(w2.v());
    y = n;
  }
  return x + y;
}
