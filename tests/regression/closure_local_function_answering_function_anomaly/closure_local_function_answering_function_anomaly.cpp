#include "closure_local_function_answering_function_anomaly.h"

uint64_t ClosureLocalFunctionAnsweringFunctionAnomaly::t() {
  return run([](uint64_t) {
    crane::fn<crane::fn<uint64_t(uint64_t)>(uint64_t)> g = [](uint64_t x) {
      return [=](uint64_t) { return x; };
    };
    g(UINT64_C(0));
    return g(UINT64_C(9));
  });
}
