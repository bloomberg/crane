#include "fold_closure_build.h"

uint64_t
FoldClosureBuild::compose_adders(const FoldClosureBuild::mylist<uint64_t> &l,
                                 uint64_t x0_) {
  return fold_left<crane::fn<uint64_t(uint64_t)>, uint64_t>(
      [](crane::fn<uint64_t(uint64_t)> acc, uint64_t h) {
        return [=, acc = std::move(acc)](uint64_t x) { return acc(h + x); };
      },
      [](uint64_t x) { return x; },
      l)(x0_);
}

FoldClosureBuild::mylist<crane::fn<uint64_t(uint64_t)>>
FoldClosureBuild::collect_adders(const FoldClosureBuild::mylist<uint64_t> &l) {
  return fold_left<FoldClosureBuild::mylist<crane::fn<uint64_t(uint64_t)>>,
                   uint64_t>(
      [](const FoldClosureBuild::mylist<crane::fn<uint64_t(uint64_t)>> &acc,
         uint64_t h) {
        return mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
            [=](uint64_t x) { return h + x; },
            acc);
      },
      mylist<crane::fn<uint64_t(uint64_t)>>::mynil(),
      l);
}

uint64_t FoldClosureBuild::apply_all(
    const FoldClosureBuild::mylist<crane::fn<uint64_t(uint64_t)>> &fns,
    uint64_t x) {
  if (std::holds_alternative<typename FoldClosureBuild::mylist<
          crane::fn<uint64_t(uint64_t)>>::Mynil>(fns.v())) {
    return 0;
  } else {
    const auto &[a0, a1] = std::get<typename FoldClosureBuild::mylist<
        crane::fn<uint64_t(uint64_t)>>::Mycons>(fns.v());
    return a0(x) + apply_all(*a1, x);
  }
}

uint64_t
FoldClosureBuild::compose_with_fix(const FoldClosureBuild::mylist<uint64_t> &l,
                                   uint64_t x0_) {
  return fold_left<crane::fn<uint64_t(uint64_t)>, uint64_t>(
      [](crane::fn<uint64_t(uint64_t)> acc, uint64_t h) {
        auto go_impl =
            [=, acc = std::move(acc)](auto &_self_go, uint64_t x) -> uint64_t {
              if (x <= 0) {
                return acc(h);
              }
              uint64_t x_ = x - 1;
              return (_self_go(_self_go, x_) + 1);
            };
        auto go = [=, go_impl = std::move(go_impl)](uint64_t x) -> uint64_t {
          return go_impl(go_impl, x);
        };
        return go;
      },
      [](uint64_t x) { return x; },
      l)(x0_);
}
