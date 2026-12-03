#include "loopify_capture_move_renamed.h"

uint64_t LoopifyCaptureMoveRenamed::partition_cps(
    const crane::fn<bool(uint64_t)> &p, const List<uint64_t> &l,
    const crane::fn<uint64_t(List<uint64_t>, List<uint64_t>)> &k) {
  crane::fn<uint64_t(List<uint64_t>, List<uint64_t>)> cur_k = k;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, rest] = *c;
    cur_k = [=, p = p](const List<uint64_t> &yes,
                       const List<uint64_t> &no) -> uint64_t {
      return p(x) ? cur_k(List<uint64_t>::cons(x, yes), no)
                  : cur_k(yes, List<uint64_t>::cons(x, no));
    };
    cur_l = rest.get();
  }
  return cur_k(List<uint64_t>::nil(), List<uint64_t>::nil());
}

uint64_t LoopifyCaptureMoveRenamed::count_evens(const List<uint64_t> &l) {
  return partition_cps(
      Nat::even, l,
      [](const List<uint64_t> &yes, List<uint64_t>) { return yes.length(); });
}

uint64_t LoopifyCaptureMoveRenamed::count_odds(const List<uint64_t> &l) {
  return partition_cps(
      Nat::even, l,
      [](List<uint64_t>, const List<uint64_t> &x) { return x.length(); });
}

bool Nat::even(uint64_t n) {
  while (n != 0) {
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return false;
    }
    uint64_t n_ = n0 - 1;
    n = n_;
  }
  return true;
}
