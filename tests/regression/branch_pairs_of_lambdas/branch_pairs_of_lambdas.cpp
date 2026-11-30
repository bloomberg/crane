#include "branch_pairs_of_lambdas.h"

uint64_t BranchPairsOfLambdas::f(bool b) {
  return (b
              ? std::make_pair(UINT64_C(0), crane::fn<uint64_t(uint64_t)>(
                                                [](uint64_t x) { return x; }))
              : std::make_pair(UINT64_C(1), crane::fn<uint64_t(uint64_t)>([](
                                                uint64_t x) {
                                              return x + 1;
                                            })))
             .first;
}
