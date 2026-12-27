#include "deep_mutual_value_converted.h"

DeepMutualValueConverted::tree<DeepMutualValueConverted::D::token>
DeepMutualValueConverted::deep(
    uint64_t n,
    DeepMutualValueConverted::tree<
        SigT<bool, DeepMutualValueConverted::Concrete::payload>> acc) {
  DeepMutualValueConverted::tree<
      SigT<bool, DeepMutualValueConverted::Concrete::payload>> cur_acc =
      std::move(acc);
  while (n != 0) {
    cur_acc = tree<SigT<bool,
                        DeepMutualValueConverted::Concrete::payload>>::node(
        token0,
        mark<SigT<bool, DeepMutualValueConverted::Concrete::payload>>::nomark(),
        forest<SigT<bool, DeepMutualValueConverted::Concrete::payload>>::fcons(
            std::move(cur_acc),
            forest<SigT<bool,
                        DeepMutualValueConverted::Concrete::payload>>::fnil()));
    --n;
  }
  return cur_acc;
}

DeepMutualValueConverted::forest<DeepMutualValueConverted::D::token>
DeepMutualValueConverted::wide(
    uint64_t n,
    DeepMutualValueConverted::forest<
        SigT<bool, DeepMutualValueConverted::Concrete::payload>> acc) {
  DeepMutualValueConverted::forest<
      SigT<bool, DeepMutualValueConverted::Concrete::payload>> cur_acc =
      std::move(acc);
  while (n != 0) {
    cur_acc = forest<SigT<bool,
                          DeepMutualValueConverted::Concrete::payload>>::fcons(
        tree<SigT<bool, DeepMutualValueConverted::Concrete::payload>>::node(
            token0,
            mark<SigT<bool,
                      DeepMutualValueConverted::Concrete::payload>>::nomark(),
            forest<SigT<bool,
                        DeepMutualValueConverted::Concrete::payload>>::fnil()),
        std::move(cur_acc));
    --n;
  }
  return cur_acc;
}

uint64_t DeepMutualValueConverted::depth(
    uint64_t fuel,
    const DeepMutualValueConverted::tree<
        SigT<bool, DeepMutualValueConverted::Concrete::payload>> &t) {
  return D::depth(fuel, t, UINT64_C(0));
}

uint64_t DeepMutualValueConverted::width(const DeepMutualValueConverted::forest<
    SigT<bool, DeepMutualValueConverted::Concrete::payload>> &f) {
  return D::width(f, UINT64_C(0));
}

uint64_t DeepMutualValueConverted::deep_run(uint64_t n) {
  return depth(n + 1, deep(n, marked));
}

uint64_t DeepMutualValueConverted::wide_run(uint64_t n) {
  return width(wide(
      n,
      forest<SigT<bool, DeepMutualValueConverted::Concrete::payload>>::fnil()));
}
