#include "method_effect_dropped.h"

/// The same as a plain function.
uint64_t MethodEffectDropped::announce_plain(
    const std::string &label, const MethodEffectDropped::Counter::counter &c) {
  const auto &[a0] = c;
  std::cout << label << '\n';
  return a0;
}

void MethodEffectDropped::unused_method(
    const MethodEffectDropped::Counter::counter &c) {
  c.announce("method");
}

void MethodEffectDropped::unused_plain(
    const MethodEffectDropped::Counter::counter &c) {
  announce_plain("plain", c);
}

uint64_t
MethodEffectDropped::ordered(const MethodEffectDropped::Counter::counter &c) {
  uint64_t x = c.announce("first");
  uint64_t y = c.announce("second");
  return (y - x > y ? 0 : y - x);
}
