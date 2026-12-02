#include "reuse_scrutinee.h"

uint64_t ReuseScrutinee::left_val(const ReuseScrutinee::tree &t) {
  if (std::holds_alternative<ReuseScrutinee::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[l, _, _] = std::get<ReuseScrutinee::tree::Node>(t.v());
    auto &&_sv0 = *l;
    if (std::holds_alternative<ReuseScrutinee::tree::Leaf>(_sv0.v())) {
      return 0;
    } else {
      const auto &[_, v, _] = std::get<ReuseScrutinee::tree::Node>(_sv0.v());
      return v;
    }
  }
}

uint64_t ReuseScrutinee::right_val(const ReuseScrutinee::tree &t) {
  if (std::holds_alternative<ReuseScrutinee::tree::Leaf>(t.v())) {
    return 0;
  } else {
    const auto &[_, _, r] = std::get<ReuseScrutinee::tree::Node>(t.v());
    auto &&_sv0 = *r;
    if (std::holds_alternative<ReuseScrutinee::tree::Leaf>(_sv0.v())) {
      return 0;
    } else {
      const auto &[_, v, _] = std::get<ReuseScrutinee::tree::Node>(_sv0.v());
      return v;
    }
  }
}

uint64_t ReuseScrutinee::subtree_sum(const ReuseScrutinee::tree &t) {
  return left_val(t) + right_val(t);
}
