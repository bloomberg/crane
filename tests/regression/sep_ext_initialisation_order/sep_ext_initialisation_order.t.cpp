#include "SepExtInitialisationOrder.h"

#include <cassert>

int main() {
  assert(SepExtInitialisationOrder::answer == 13);
  assert(SepExtInitialisationOrder::on_demand(0) == 28);
  return 0;
}
