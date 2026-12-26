#include <result_bind_tail.h>

#include <cassert>

int main() {
  for (unsigned n : {4u, 200000u}) {
    assert(ResultBindTail::rows_run(n, 2) == 2 * n + 2);
    assert(ResultBindTail::rows_run(n, 0) == 0);
    assert(ResultBindTail::sum_run(n, 2) == n + 1);
    assert(ResultBindTail::sum_run(n, 0) == 100);
  }
  return 0;
}
