#include <sequential_itree_refuses_interpretation.h>

#include <cassert>

int main() {
  using T = SequentialItreeRefusesInterpretation;
  auto direct = T::direct();
  assert(direct.first == 4u && direct.second == 4u);
  auto passed = T::passed();
  assert(passed.first == 3u && passed.second == 3u);
  assert(T::functions() == 5u);
  return 0;
}
