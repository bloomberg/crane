#include "mutual_lambda_ground_instance.h"

uint64_t MutualLambdaGroundInstance::dbl(uint64_t k) { return k + k; }

uint64_t MutualLambdaGroundInstance::run(uint64_t n) {
  return f<List<uint64_t>>(
      [](const List<uint64_t> &_x) { return _x.length(); },
      List<uint64_t>::of({1, 2, 3}),
      n);
}
