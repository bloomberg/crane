#include "splice_partner_other_instance.h"

uint64_t SplicePartnerOtherInstance::weight(bool b) {
  if (b) {
    return 10;
  }
  return 20;
}

uint64_t SplicePartnerOtherInstance::run(uint64_t n) {
  return f<List<uint64_t>>(
      [](const List<uint64_t> &_x) { return _x.length(); },
      List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(UINT64_C(3), List<uint64_t>::nil()))),
      n);
}
