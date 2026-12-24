#include "nonatomic_rc_reified_tree_parameter.h"

uint64_t NonatomicRcReifiedTreeParameter::obv(
    const std::shared_ptr<ITree<uint64_t>> &t0) {
  auto _cs = runv<uint64_t>(500, t0);
  if (_cs.has_value()) {
    const uint64_t &n = *_cs;
    return n;
  }
  return 0;
}

std::shared_ptr<ITree<uint64_t>> NonatomicRcReifiedTreeParameter::idt(
    const std::shared_ptr<ITree<uint64_t>> &t0) {
  return itree_tau(t0);
}

std::shared_ptr<ITree<uint64_t>>
NonatomicRcReifiedTreeParameter::addt(uint64_t n,
                                      std::shared_ptr<ITree<uint64_t>> t0) {
  return itree_bind(std::move(t0),
                    [=](uint64_t x) { return itree_ret(x + n); });
}

std::shared_ptr<ITree<uint64_t>>
NonatomicRcReifiedTreeParameter::taus(uint64_t k,
                                      std::shared_ptr<ITree<uint64_t>> t0) {
  if (k == 0) {
    return t0;
  }
  uint64_t k_ = k - 1;
  return itree_tau(taus(k_, std::move(t0)));
}

std::shared_ptr<ITree<uint64_t>> NonatomicRcReifiedTreeParameter::run_held(
    const NonatomicRcReifiedTreeParameter::held &h) {
  if (std::holds_alternative<NonatomicRcReifiedTreeParameter::held::Held0>(
          h.v())) {
    const auto &[t0, n] =
        std::get<NonatomicRcReifiedTreeParameter::held::Held0>(h.v());
    return addt(n, t0);
  } else {
    const auto &[a, b] =
        std::get<NonatomicRcReifiedTreeParameter::held::Pair>(h.v());
    const NonatomicRcReifiedTreeParameter::held &b_value = *b;
    return itree_bind(run_held(*a), [=, b_value = b_value](uint64_t x) {
      return itree_bind(run_held(b_value),
                        [=](uint64_t y) { return itree_ret(x * y); });
    });
  }
}

NonatomicRcReifiedTreeParameter::held NonatomicRcReifiedTreeParameter::mk_held(
    const std::shared_ptr<ITree<uint64_t>> &t0) {
  return held::pair(held::held0(t0, 1), held::held0(idt(t0), 2));
}

std::shared_ptr<ITree<uint64_t>>
NonatomicRcReifiedTreeParameter::scale(std::shared_ptr<ITree<uint64_t>> t0,
                                       uint64_t k) {
  return itree_tau(
      itree_bind(std::move(t0), [=](uint64_t x) { return itree_ret(x * k); }));
}

List<uint64_t> NonatomicRcReifiedTreeParameter::apply_all(
    const crane::fn<std::shared_ptr<ITree<uint64_t>>(uint64_t)> &f,
    const List<uint64_t> &ks) {
  return ks.template map<uint64_t>([=, f = f](uint64_t k) {
    return obv(f(k));
  });
}
