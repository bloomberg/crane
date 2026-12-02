#include "forward_spec_ascii.h"

uint64_t ForwardSpecAscii::helper_nat(uint64_t n) { return n + 1; }

uint64_t ForwardSpecAscii::bump_node(const ForwardSpecAscii::node &x) {
  if (std::holds_alternative<ForwardSpecAscii::node::ANode>(x.v())) {
    const auto &[n] = std::get<ForwardSpecAscii::node::ANode>(x.v());
    return helper_nat(n);
  } else {
    const auto &[n] = std::get<ForwardSpecAscii::node::BNode>(x.v());
    return helper_nat(n);
  }
}
