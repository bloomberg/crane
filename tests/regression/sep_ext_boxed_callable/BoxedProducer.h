#pragma once
/// @file

#include "crane_fn.h"
#include <cstdint>

#include "Specif.h"

namespace BoxedProducer {
/// Two-argument callables stored where their type is erased: as the second
/// component of a dependent pair and in a record field. Both are boxed whole,
/// as one curried callable from box to box.
using T = crane::obj;
[[gnu::used]] inline const Specif::SigT<bool, T> adder =
    Specif::SigT<bool, T>::existt(
        true,
        crane_erase_fn([](const crane::obj &_any_x, const crane::obj &_any_y) {
          uint64_t y = crane::any_cast<uint64_t>(_any_y);
          uint64_t x = crane::any_cast<uint64_t>(_any_x);
          return x + y * 2;
        }));

struct holder {
  bool tag;
  T payload;
};

[[gnu::used]] inline const holder held = holder{
    true, crane_erase_fn([](uint64_t x, uint64_t y) { return x * 10 + y; })};
} // namespace BoxedProducer
