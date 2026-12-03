#include "tailrec_reorder_probe.h"

std::pair<TailrecReorderProbe::mylist<uint64_t>,
          TailrecReorderProbe::mylist<uint64_t>>
TailrecReorderProbe::dual_accum(
    const TailrecReorderProbe::mylist<uint64_t> &l,
    const TailrecReorderProbe::mylist<uint64_t> &acc1,
    const TailrecReorderProbe::mylist<uint64_t> &acc2) {
  TailrecReorderProbe::mylist<uint64_t> cur_acc2 = acc2;
  TailrecReorderProbe::mylist<uint64_t> cur_acc1 = acc1;
  const TailrecReorderProbe::mylist<uint64_t> *cur_l = &l;
  while (const auto *m =
             std::get_if<TailrecReorderProbe::mylist<uint64_t>::Mycons>(
                 &cur_l->v())) {
    const auto &[h, t] = *m;
    cur_acc2 = mylist<uint64_t>::mycons(h + 1, std::move(cur_acc2));
    cur_acc1 = mylist<uint64_t>::mycons(h, std::move(cur_acc1));
    cur_l = t.get();
  }
  return std::make_pair(cur_acc1, cur_acc2);
}

TailrecReorderProbe::mylist<uint64_t>
TailrecReorderProbe::weave(TailrecReorderProbe::mylist<uint64_t> l1,
                           TailrecReorderProbe::mylist<uint64_t> l2,
                           const TailrecReorderProbe::mylist<uint64_t> &acc) {
  TailrecReorderProbe::mylist<uint64_t> cur_acc = acc;
  TailrecReorderProbe::mylist<uint64_t> cur_l2 = std::move(l2);
  TailrecReorderProbe::mylist<uint64_t> cur_l1 = std::move(l1);
  while (const auto *m =
             std::get_if<TailrecReorderProbe::mylist<uint64_t>::Mycons>(
                 &cur_l1.v())) {
    const auto &[h1, t1] = *m;
    if (std::holds_alternative<TailrecReorderProbe::mylist<uint64_t>::Mynil>(
            cur_l2.v())) {
      return my_rev_append<uint64_t>(cur_acc, cur_l1);
    }
    const auto &[h2, t2] =
        std::get<TailrecReorderProbe::mylist<uint64_t>::Mycons>(cur_l2.v());
    cur_acc = mylist<uint64_t>::mycons(
        std::move(h2), mylist<uint64_t>::mycons(h1, std::move(cur_acc)));
    cur_l2 = TailrecReorderProbe::mylist<uint64_t>(*t2);
    cur_l1 = TailrecReorderProbe::mylist<uint64_t>(*t1);
  }
  return my_rev_append<uint64_t>(cur_acc, std::move(cur_l2));
}
