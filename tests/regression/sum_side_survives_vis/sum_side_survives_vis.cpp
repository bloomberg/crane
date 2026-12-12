#include "sum_side_survives_vis.h"

std::shared_ptr<ITree<uint64_t>> SumSideSurvivesVis::tl() {
  return itree_trigger(sum1_inl(AE::A0));
}

std::shared_ptr<ITree<uint64_t>> SumSideSurvivesVis::tr() {
  return itree_trigger(sum1_inr(AE::A0));
}

std::shared_ptr<ITree<uint64_t>> SumSideSurvivesVis::vr() {
  return itree_vis(sum1_inr(AE::A0), [](const auto &n) {
    return itree_ret(crane::any_cast<uint64_t>(n));
  });
}

uint64_t
SumSideSurvivesVis::first_side(const std::shared_ptr<ITree<uint64_t>> &t) {
  itreeF_t<uint64_t> _cs = t->observe();
  if (std::holds_alternative<typename ITree<uint64_t>::Ret>(_cs)) {
    uint64_t _x = std::get_if<typename ITree<uint64_t>::Ret>(&_cs)->value;
    return 0;
  } else if (std::holds_alternative<typename ITree<uint64_t>::Tau>(_cs)) {
    auto _x = std::get_if<typename ITree<uint64_t>::Tau>(&_cs)->next;
    return 0;
  } else {
    auto e = crane_event_as<Sum1<AE, AE, crane::obj>>(
        std::get_if<typename ITree<uint64_t>::Vis>(&_cs)->effect);
    auto _x = std::get_if<typename ITree<uint64_t>::Vis>(&_cs)->cont;
    return side(e);
  }
}
