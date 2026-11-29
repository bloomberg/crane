#include "rank3_method_observer.h"

uint64_t Rank3MethodObserver::b2n(bool b) {
  if (b) {
    return UINT64_C(1);
  } else {
    return UINT64_C(0);
  }
}
