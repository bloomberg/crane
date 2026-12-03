#include "reuse_scrutinee.h"

uint64_t ReuseScrutinee::left_val(const ReuseScrutinee::tree &t) {
  if (std::holds_alternative<ReuseScrutinee::tree::Leaf>(t.v())) {
    return 0;
  }
  const auto &[l, _, _] = std::get<ReuseScrutinee::tree::Node>(t.v());
  if (std::holds_alternative<ReuseScrutinee::tree::Leaf>(l->v())) {
    return 0;
  }
  const auto &[_, v, _] = std::get<ReuseScrutinee::tree::Node>(l->v());
  return v;
}

uint64_t ReuseScrutinee::right_val(const ReuseScrutinee::tree &t) {
  if (std::holds_alternative<ReuseScrutinee::tree::Leaf>(t.v())) {
    return 0;
  }
  const auto &[_, _, r] = std::get<ReuseScrutinee::tree::Node>(t.v());
  if (std::holds_alternative<ReuseScrutinee::tree::Leaf>(r->v())) {
    return 0;
  }
  const auto &[_, v, _] = std::get<ReuseScrutinee::tree::Node>(r->v());
  return v;
}

uint64_t ReuseScrutinee::subtree_sum(const ReuseScrutinee::tree &t) {
  return left_val(t) + right_val(t);
}
