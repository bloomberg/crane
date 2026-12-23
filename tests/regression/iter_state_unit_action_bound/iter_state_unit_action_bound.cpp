#include "iter_state_unit_action_bound.h"

uint64_t IterStateUnitActionBound::t() {
  auto f = [](std::pair<uint64_t,
                        crane::fn<std::monostate()>> s)
      -> Sum<std::pair<uint64_t, crane::fn<std::monostate()>>, crane::fn<std::monostate()>> {
    auto [k, y] = std::move(s);
    if (k == 0) {
      return Sum<std::pair<uint64_t, crane::fn<std::monostate()>>,
                 crane::fn<std::monostate()>>::inr(std::move(y));
    }
    uint64_t k0 = k - 1;
    std::cout << "q";
    crane::fn<std::monostate()> z = y;
    return Sum<std::pair<uint64_t, crane::fn<std::monostate()>>,
               crane::fn<std::monostate()>>::inl(
        std::make_pair(k0, std::move(z)));
  };
  crane::fn<std::monostate()> m =
      itree_iter(std::move(f),
                 std::make_pair(UINT64_C(1), crane::fn<std::monostate()>([]() {
                   std::cout << "a";
                   return std::monostate{};
                 })));
  m();
  return 4;
}
