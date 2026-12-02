#include "loop_acc_curried_partial_app.h"

bool LoopAccCurriedPartialApp::r(const List<uint64_t> &l) {
  const crane::fn<bool(uint64_t, bool)> &acc =
      [](uint64_t n, bool b) { return b && n == 0; };
  uint64_t x = 5;
  bool x0 = true;
  // Tail recursion as a loop.
  crane::fn<bool(uint64_t, bool)> cur_acc = acc;
  const List<uint64_t> *cur_l0 = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l0->v())) {
      return cur_acc(x, x0);
    } else {
      const auto &[_, t] = std::get<List<uint64_t>::Cons>(cur_l0->v());
      const List<uint64_t> &t_value = *t;
      cur_acc = [=](uint64_t, bool x1) { return cur_acc(UINT64_C(0), x1); };
      cur_l0 = &t_value;
    }
  }
}
