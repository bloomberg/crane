#include "method_effect_dropped.h"

uint64_t MethodEffectDropped::announce_plain(
    const std::string &label, const MethodEffectDropped::Counter::counter &c) {
  const auto &[n] = c;
  std::cout << label << '\n';
  return n;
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
  return crane::saturating_sub(y, x);
}
