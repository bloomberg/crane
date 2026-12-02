#include "program_fixpoint.h"

List<uint64_t>
ProgFix::interleave_func(const SigT<List<uint64_t>, List<uint64_t>> &x) {
  List<uint64_t> l1 = x.projT1();
  List<uint64_t> l2 = x.projT2();
  crane::fn<List<uint64_t>(List<uint64_t>, List<uint64_t>)> interleave0 =
      [](const List<uint64_t> &l3, const List<uint64_t> &l4) {
        SigT<List<uint64_t>, List<uint64_t>> y =
            SigT<List<uint64_t>, List<uint64_t>>::existt(l3, l4);
        return interleave_func(y);
      };
  if (std::holds_alternative<List<uint64_t>::Nil>(l1.v_mut())) {
    return l2;
  } else {
    auto &[x0, xs] = std::get<List<uint64_t>::Cons>(l1.v_mut());
    return List<uint64_t>::cons(std::move(x0), interleave0(std::move(l2), *xs));
  }
}

List<uint64_t> ProgFix::interleave(const List<uint64_t> &l1,
                                   const List<uint64_t> &l2) {
  return interleave_func(SigT<List<uint64_t>, List<uint64_t>>::existt(l1, l2));
}
