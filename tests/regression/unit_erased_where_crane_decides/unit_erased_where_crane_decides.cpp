#include "unit_erased_where_crane_decides.h"

void UnitErasedWhereCraneDecides::say(const std::string &s) { std::cout << s; }

UnitErasedWhereCraneDecides::ev UnitErasedWhereCraneDecides::mk() {
  return ev::tock(3);
}

uint64_t UnitErasedWhereCraneDecides::go(UnitErasedWhereCraneDecides::Sig s) {
  switch (s) {
  case Sig::STOP: {
    return 0;
  }
  case Sig::GO: {
    return 1;
  }
  default:
    std::unreachable();
  }
}

uint64_t UnitErasedWhereCraneDecides::t() {
  crane::fn<void()> act = []() { say("a"); };
  act();
  act();
  say("b");
  say("x");
  return mk().weigh() + ev::tick(2).weigh() + go(Sig::GO) +
         box<std::monostate>::box0(std::monostate{}, 3).held() + UINT64_C(2);
}
