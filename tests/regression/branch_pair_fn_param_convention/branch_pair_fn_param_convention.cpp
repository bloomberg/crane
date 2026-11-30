#include "branch_pair_fn_param_convention.h"

uint64_t BranchPairFnParamConvention::t(bool b) {
  return (b
              ? std::make_pair(
                    crane::fn<BranchPairFnParamConvention::pt(String)>([](
                        const String &y) -> BranchPairFnParamConvention::pt {
                      if (std::holds_alternative<typename String::EmptyString>(
                              y.v())) {
                        return pt{UINT64_C(1), true};
                      } else {
                        return pt{UINT64_C(9), true};
                      }
                    }),
                    UINT64_C(0))
              : std::make_pair(
                    crane::fn<BranchPairFnParamConvention::pt(String)>(
                        [](String) { return pt{UINT64_C(2), true}; }),
                    UINT64_C(0)))
             .first(String::emptystring()).px;
}
