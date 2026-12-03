#include "hkt_class_param.h"

uint64_t HktClassParam::run(uint64_t k) {
  return HktClassParam::ListContainer::template toList<uint64_t>(
      build<HktClassParam::ListContainer>(List<uint64_t>::of({1, 2,
                                                              3})))
             .length() +
         k;
}
