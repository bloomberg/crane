#include "mutual_value_deep_copy.h"

bool MutualValueDeepCopy::reaches_end_a(const MutualValueDeepCopy::a &x) {
  // Tail recursion as a loop.
  const MutualValueDeepCopy::a *cur_x = &x;
  while (true) {
    if (std::holds_alternative<MutualValueDeepCopy::a::AEnd>(cur_x->v())) {
      return true;
    } else {
      const auto &[_, y] = std::get<MutualValueDeepCopy::a::ANode>(cur_x->v());
      auto &&_sv0 = *y;
      const auto &[x0] = std::get<MutualValueDeepCopy::b::BNode>(_sv0.v());
      cur_x = x0.get();
    }
  }
}

bool MutualValueDeepCopy::reaches_end_b(const MutualValueDeepCopy::b &y) {
  // Tail recursion as a loop.
  const MutualValueDeepCopy::b *cur_y = &y;
  while (true) {
    const auto &[x] = std::get<MutualValueDeepCopy::b::BNode>(cur_y->v());
    auto &&_sv0 = *x;
    if (std::holds_alternative<MutualValueDeepCopy::a::AEnd>(_sv0.v())) {
      return true;
    } else {
      const auto &[_, y0] = std::get<MutualValueDeepCopy::a::ANode>(_sv0.v());
      cur_y = y0.get();
    }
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
