#include "local_fixpoint_polymorphic_action_record_ir.h"

bool LocalFixpointPolymorphicActionRecordIr::p() {
  auto go_impl =
      [](auto &_self_go, uint64_t n,
         LocalFixpointPolymorphicActionRecordIr::job<std::string>) -> bool {
        if (n == 0) {
          return true;
        }
        uint64_t k = n - 1;
        crane::fn<bool(std::string)> f = [=](std::string y) {
          return _self_go(_self_go, k,
                          job<std::string>{y, [=](uint64_t) { return y; }});
        };
        f("a");
        return f("b");
      };
  uint64_t n0 = 1;
  LocalFixpointPolymorphicActionRecordIr::job<std::string> _x1 =
      job<std::string>{"c", [](uint64_t) { return std::string("c"); }};
  return go_impl(go_impl, n0, std::move(_x1));
}

uint64_t LocalFixpointPolymorphicActionRecordIr::t() {
  bool b = p();
  if (b) {
    return 1;
  }
  return 2;
}
