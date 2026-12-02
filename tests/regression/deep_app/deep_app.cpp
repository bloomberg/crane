#include "deep_app.h"

DeepApp::mylist<uint64_t> DeepApp::build(uint64_t n,
                                         DeepApp::mylist<uint64_t> acc) {
  // Tail recursion as a loop.
  DeepApp::mylist<uint64_t> cur_acc = std::move(acc);
  while (n != 0) {
    uint64_t n_ = n - 1;
    cur_acc = mylist<uint64_t>::mycons(n, std::move(cur_acc));
    n = n_;
  }
  return cur_acc;
}

DeepApp::mylist<uint64_t> DeepApp::map_id(const DeepApp::mylist<uint64_t> &l) {
  return map<uint64_t, uint64_t>([](uint64_t x) { return x; }, l);
}

DeepApp::mylist<uint64_t>
DeepApp::append_lists(const DeepApp::mylist<uint64_t> &l1,
                      DeepApp::mylist<uint64_t> l2) {
  return app<uint64_t>(l1, std::move(l2));
}

uint64_t DeepApp::head_or_zero(const DeepApp::mylist<uint64_t> &l) {
  if (std::holds_alternative<DeepApp::mylist<uint64_t>::Mynil>(l.v())) {
    return 0;
  } else {
    const auto &[x, _] = std::get<DeepApp::mylist<uint64_t>::Mycons>(l.v());
    return x;
  }
}
