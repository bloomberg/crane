#include "deep_destruct.h"

DeepDestruct::mylist<uint64_t>
DeepDestruct::build_aux(uint64_t n, DeepDestruct::mylist<uint64_t> acc) {
  DeepDestruct::mylist<uint64_t> cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t n_ = n - 1;
    cur_acc = mylist<uint64_t>::mycons(n, std::move(cur_acc));
    n = n_;
  }
  return cur_acc;
}

DeepDestruct::mylist<uint64_t> DeepDestruct::build(uint64_t n) {
  return build_aux(n, mylist<uint64_t>::mynil());
}

uint64_t DeepDestruct::head_or_zero(const DeepDestruct::mylist<uint64_t> &l) {
  if (std::holds_alternative<DeepDestruct::mylist<uint64_t>::Mynil>(l.v())) {
    return 0;
  }
  const auto &[x, _] = std::get<DeepDestruct::mylist<uint64_t>::Mycons>(l.v());
  return x;
}
