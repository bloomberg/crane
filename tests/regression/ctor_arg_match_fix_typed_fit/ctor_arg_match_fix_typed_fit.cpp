#include "ctor_arg_match_fix_typed_fit.h"

CtorArgMatchFixTypedFit::r3
CtorArgMatchFixTypedFit::f(std::optional<uint64_t> o) {
  return r3{
      [&]() -> uint64_t {
        if (o.has_value()) {
          const uint64_t &h = *o;
          return hd_or<uint64_t>(h, []() {
            List<bool> l = List<bool>::nil();
            List<uint64_t> acc = List<uint64_t>::nil();
            if (std::holds_alternative<List<bool>::Nil>(l.v())) {
              return acc;
            }
            return List<uint64_t>::nil();
          }());
        }
        return 0;
      }(),
      List<uint64_t>::nil(),
      true};
}
