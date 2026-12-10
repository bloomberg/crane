#include <deque_fold_sig_function_acc.h>

#include <cassert>
#include <deque>

int main() {
  using M = DequeFoldSigFunctionAcc;
  assert(M::f(std::deque<uint64_t>{5u})(1u) == 6u);
  assert(M::f(std::deque<uint64_t>{})(1u) == 0u);
  return 0;
}
