#include "mutual_value_deep_copy.h"

bool MutualValueDeepCopy::reaches_end_a(const MutualValueDeepCopy::a &x) {
  const MutualValueDeepCopy::a *cur_x = &x;
  while (const auto *a =
             std::get_if<MutualValueDeepCopy::a::ANode>(&cur_x->v())) {
    const auto &[_, y] = *a;
    const auto &[x0] = std::get<MutualValueDeepCopy::b::BNode>(y->v());
    cur_x = x0.get();
  }
  return true;
}

bool MutualValueDeepCopy::reaches_end_b(const MutualValueDeepCopy::b &y) {
  const MutualValueDeepCopy::b *cur_y = &y;
  while (true) {
    const auto &[x] = std::get<MutualValueDeepCopy::b::BNode>(cur_y->v());
    if (std::holds_alternative<MutualValueDeepCopy::a::AEnd>(x->v())) {
      return true;
    }
    const auto &[_, y0] = std::get<MutualValueDeepCopy::a::ANode>(x->v());
    cur_y = y0.get();
  }
}

std::pair<MutualValueDeepCopy::a, MutualValueDeepCopy::a>
MutualValueDeepCopy::dup_a(const MutualValueDeepCopy::a &x) {
  return std::make_pair(x, x);
}

bool MutualValueDeepCopy::copied_reaches_end(const MutualValueDeepCopy::a &x) {
  auto [x1, x2] = dup_a(x);
  return reaches_end_a(x1) && reaches_end_a(x2);
}
