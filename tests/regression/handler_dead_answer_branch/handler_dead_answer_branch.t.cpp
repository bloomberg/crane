#include <handler_dead_answer_branch.h>

#include <cassert>

int main() {
  using T = HandlerDeadAnswerBranch;
  assert(T::use_answer() == 3u);
  auto r = T::use_count();
  assert(r.first == 4u && r.second == 4u);
  assert(T::use_pure(0) == 7u);
  assert(T::use_pure(4) == 5u);
  return 0;
}
