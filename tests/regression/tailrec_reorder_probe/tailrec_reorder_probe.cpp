#include "tailrec_reorder_probe.h"

std::pair<TailrecReorderProbe::mylist<uint64_t>,
          TailrecReorderProbe::mylist<uint64_t>>
TailrecReorderProbe::dual_accum(
    const TailrecReorderProbe::mylist<uint64_t> &l,
    const TailrecReorderProbe::mylist<uint64_t> &acc1,
    const TailrecReorderProbe::mylist<uint64_t> &acc2) {
  // Tail recursion as a loop.
  TailrecReorderProbe::mylist<uint64_t> cur_acc2 = acc2;
  TailrecReorderProbe::mylist<uint64_t> cur_acc1 = acc1;
  const TailrecReorderProbe::mylist<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<TailrecReorderProbe::mylist<uint64_t>::Mynil>(
            cur_l->v())) {
      return std::make_pair(cur_acc1, cur_acc2);
    } else {
      const auto &[h, t] =
          std::get<TailrecReorderProbe::mylist<uint64_t>::Mycons>(cur_l->v());
      cur_acc2 = mylist<uint64_t>::mycons(h + 1, std::move(cur_acc2));
      cur_acc1 = mylist<uint64_t>::mycons(h, std::move(cur_acc1));
      cur_l = t.get();
    }
  }
}

TailrecReorderProbe::mylist<uint64_t>
TailrecReorderProbe::weave(TailrecReorderProbe::mylist<uint64_t> l1,
                           TailrecReorderProbe::mylist<uint64_t> l2,
                           const TailrecReorderProbe::mylist<uint64_t> &acc) {
  // Tail recursion as a loop.
  TailrecReorderProbe::mylist<uint64_t> cur_acc = acc;
  TailrecReorderProbe::mylist<uint64_t> cur_l2 = std::move(l2);
  TailrecReorderProbe::mylist<uint64_t> cur_l1 = std::move(l1);
  while (true) {
    if (std::holds_alternative<TailrecReorderProbe::mylist<uint64_t>::Mynil>(
            cur_l1.v())) {
      return my_rev_append<uint64_t>(cur_acc, std::move(cur_l2));
    } else {
      const auto &[h1, t1] =
          std::get<TailrecReorderProbe::mylist<uint64_t>::Mycons>(cur_l1.v());
      if (std::holds_alternative<TailrecReorderProbe::mylist<uint64_t>::Mynil>(
              cur_l2.v_mut())) {
        return my_rev_append<uint64_t>(cur_acc, cur_l1);
      } else {
        auto &[h2, t2] =
            std::get<TailrecReorderProbe::mylist<uint64_t>::Mycons>(
                cur_l2.v_mut());
        cur_acc = mylist<uint64_t>::mycons(
            std::move(h2), mylist<uint64_t>::mycons(h1, std::move(cur_acc)));
        cur_l2 = TailrecReorderProbe::mylist<uint64_t>(*t2);
        cur_l1 = TailrecReorderProbe::mylist<uint64_t>(*t1);
      }
    }
  }
}
