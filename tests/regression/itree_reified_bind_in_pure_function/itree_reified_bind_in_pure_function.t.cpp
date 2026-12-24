#include <itree_reified_bind_in_pure_function.h>

#include <cassert>

int main() {
  assert(ItreeReifiedBindInPureFunction::a == 2u);
  assert(ItreeReifiedBindInPureFunction::b == 2u);
  assert(ItreeReifiedBindInPureFunction::c == 1u);
  assert(ItreeReifiedBindInPureFunction::d == 1u);
  assert(ItreeReifiedBindInPureFunction::e == 5u);
  assert(ItreeReifiedBindInPureFunction::g == 2u);
  assert(ItreeReifiedBindInPureFunction::h == 5u);
  return 0;
}
