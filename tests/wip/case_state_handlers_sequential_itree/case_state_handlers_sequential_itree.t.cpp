#include <case_state_handlers_sequential_itree.h>

#include <cassert>

int main() {
  auto r = CaseStateHandlersSequentialItree::t();
  assert(r.first == 3u && r.second == 3u);
  return 0;
}
