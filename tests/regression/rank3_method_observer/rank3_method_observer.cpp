#include "rank3_method_observer.h"

uint64_t Rank3MethodObserver::b2n(bool b) {
  if (b) {
    return 1;
  }
  return 0;
}
