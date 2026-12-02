#include "rose_shared_suffix_drain_size.h"

uint64_t
RoseSharedSuffixDrainSize::rsize(const RoseSharedSuffixDrainSize::rose &t) {
  const auto &[_, cs] = std::get<RoseSharedSuffixDrainSize::rose::Node>(t.v());
  return [&]() {
    auto go_impl =
        [](auto &_self_go,
           const List<RoseSharedSuffixDrainSize::rose> &l) -> uint64_t {
          if (std::holds_alternative<List<RoseSharedSuffixDrainSize::rose>::Nil>(
                  l.v())) {
            return 0;
          } else {
            const auto &[c, r] =
                std::get<List<RoseSharedSuffixDrainSize::rose>::Cons>(l.v());
            return rsize(c) + _self_go(_self_go, *r);
          }
        };
    auto go = [&](const List<RoseSharedSuffixDrainSize::rose> &l) -> uint64_t {
      return go_impl(go_impl, l);
    };
    return go(*cs);
  }() + 1;
}

uint64_t RoseSharedSuffixDrainSize::run(uint64_t n) {
  List<RoseSharedSuffixDrainSize::rose> t =
      List<RoseSharedSuffixDrainSize::rose>::cons(
          rose::node(n, List<RoseSharedSuffixDrainSize::rose>::nil()),
          List<RoseSharedSuffixDrainSize::rose>::cons(
              rose::node(n + 1, List<RoseSharedSuffixDrainSize::rose>::nil()),
              List<RoseSharedSuffixDrainSize::rose>::cons(
                  rose::node(n + 1 + 1,
                             List<RoseSharedSuffixDrainSize::rose>::nil()),
                  List<RoseSharedSuffixDrainSize::rose>::cons(
                      rose::node(n,
                                 List<RoseSharedSuffixDrainSize::rose>::nil()),
                      List<RoseSharedSuffixDrainSize::rose>::nil()))));
  uint64_t a = rsize(rose::node(UINT64_C(1), t));
  uint64_t b = rsize(rose::node(UINT64_C(2), t));
  uint64_t c = rsize(rose::node(UINT64_C(3), std::move(t)));
  return a + b + c;
}
