#include "loop_acc_curried_closure_flat.h"

LoopAccCurriedClosureFlat::st<uint64_t>
LoopAccCurriedClosureFlat::f(uint64_t x) {
  return [&]() {
    auto go =
        [=](List<uint64_t> l,
            crane::fn<LoopAccCurriedClosureFlat::st<uint64_t>(
                crane::fn<LoopAccCurriedClosureFlat::st<uint64_t>(uint64_t)>,
                uint64_t)> acc,
            crane::fn<LoopAccCurriedClosureFlat::st<uint64_t>(uint64_t)> x0,
            uint64_t x1) -> LoopAccCurriedClosureFlat::st<uint64_t> {
          crane::fn<LoopAccCurriedClosureFlat::st<uint64_t>(
              crane::fn<LoopAccCurriedClosureFlat::st<uint64_t>(uint64_t)>,
              uint64_t)> cur_acc = std::move(acc);
          List<uint64_t> cur_l = std::move(l);
          while (auto *c0 = std::get_if<List<uint64_t>::Cons>(&cur_l.v_mut())) {
            const auto &[_, r] = *c0;
            cur_acc = []() {
              crane::fn<LoopAccCurriedClosureFlat::st<uint64_t>(
                  LoopAccCurriedClosureFlat::r3, uint64_t)> cf =
                  [](LoopAccCurriedClosureFlat::r3, uint64_t) {
                    return sret<uint64_t>(0);
                  };
              crane::fn<LoopAccCurriedClosureFlat::r3(
                  crane::fn<LoopAccCurriedClosureFlat::st<uint64_t>(uint64_t)>)> cg =
                  [](crane::fn<
                      LoopAccCurriedClosureFlat::st<uint64_t>(uint64_t)>) {
                    return r3{0, List<uint64_t>::nil(), true};
                  };
              return [=, cf = std::move(cf), cg = std::move(cg)](
                  const crane::fn<
                      LoopAccCurriedClosureFlat::st<uint64_t>(uint64_t)> &c) {
                return [=, c = c, cf = cf, cg = cg](uint64_t _pa0) {
                  return cf(cg(c), _pa0);
                };
              };
            }();
            cur_l = List<uint64_t>(*r);
          }
          return cur_acc(std::move(x0), x1);
        };
    return [=](uint64_t _pa0) {
      return go(
          List<uint64_t>::nil(),
          [](crane::fn<LoopAccCurriedClosureFlat::st<uint64_t>(uint64_t)>,
             uint64_t) { return sret<uint64_t>(0); },
          [](uint64_t) { return sret<uint64_t>(0); },
          _pa0);
    };
  }()(x);
}
