#include "instance_forwards_dicts.h"

uint64_t
InstanceForwardsDicts::sum_exp(const InstanceForwardsDicts::exp<uint64_t> &e) {
  if (std::holds_alternative<InstanceForwardsDicts::exp<uint64_t>::Lit>(e.v())) {
    const auto &[t, x] =
        std::get<InstanceForwardsDicts::exp<uint64_t>::Lit>(e.v());
    switch (t) {
    case Tag::A: {
      return x;
    }
    case Tag::B: {
      return 100 + x;
    }
    default:
      std::unreachable();
    }
  } else if (
      std::holds_alternative<InstanceForwardsDicts::exp<uint64_t>::Ops>(e.v())) {
    return 0;
  } else if (
      std::holds_alternative<InstanceForwardsDicts::exp<uint64_t>::Neg>(e.v())) {
    const auto &[n, e_] =
        std::get<InstanceForwardsDicts::exp<uint64_t>::Neg>(e.v());
    return n + sum_exp(*e_);
  } else {
    const auto &[m] =
        std::get<InstanceForwardsDicts::exp<uint64_t>::EMeta>(e.v());
    auto &&_sv0 = *m;
    if (std::holds_alternative<InstanceForwardsDicts::meta<uint64_t>::MNull>(
            _sv0.v())) {
      return 0;
    } else {
      const auto &[e_] =
          std::get<InstanceForwardsDicts::meta<uint64_t>::MExp>(_sv0.v());
      return sum_exp(*e_);
    }
  }
}
