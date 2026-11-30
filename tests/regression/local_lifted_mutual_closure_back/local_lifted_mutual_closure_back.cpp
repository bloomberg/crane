#include "local_lifted_mutual_closure_back.h"

uint64_t LocalLiftedMutualClosureBack::run(uint64_t k, uint64_t n) {
  return run_crane_f(
      [](const List<uint64_t> &_x) { return _x.length(); },
      List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil()))),
      n,
      k) +
         run_crane_f(
             [](bool b) -> uint64_t {
               if (b) {
                 return 1;
               }
               return 2;
             },
             true,
             n,
             k);
}
