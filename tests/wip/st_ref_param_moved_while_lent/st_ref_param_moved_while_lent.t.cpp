// Expected t_1 == 0 once extraction passes the IR check.
#include <st_ref_param_moved_while_lent.h>
#include <cassert>
int main() {
  assert(STRefParamMovedWhileLent::t_1 == 0);
  return 0;
}
