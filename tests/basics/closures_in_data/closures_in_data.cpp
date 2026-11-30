#include "closures_in_data.h"

List<uint64_t>
ClosuresInData::apply_all(const List<crane::fn<uint64_t(uint64_t)>> &fns,
                          uint64_t x) {
  return fns.template map<uint64_t>(
      [=](const crane::fn<uint64_t(uint64_t)> &f) { return f(x); });
}

uint64_t ClosuresInData::apply_forward(const ClosuresInData::transform &t,
                                       uint64_t x) {
  return t.forward(x);
}

uint64_t ClosuresInData::apply_backward(const ClosuresInData::transform &t,
                                        uint64_t x) {
  return t.backward(x);
}

uint64_t
ClosuresInData::compose_all(const List<crane::fn<uint64_t(uint64_t)>> &fns,
                            uint64_t x) {
  return fns.template fold_left<uint64_t>(
      [](uint64_t acc,
         const crane::fn<uint64_t(uint64_t)> &f) { return f(acc); },
      x);
}

uint64_t ClosuresInData::maybe_apply(
    const std::optional<crane::fn<uint64_t(uint64_t)>> &mf, uint64_t x) {
  if (mf.has_value()) {
    const crane::fn<uint64_t(uint64_t)> &f = *mf;
    return f(x);
  } else {
    return x;
  }
}
