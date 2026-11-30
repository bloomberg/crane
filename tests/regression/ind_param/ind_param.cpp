#include "ind_param.h"

uint64_t IndParam::NatContainer::size(const IndParam::NatContainer::t &c) {
  if (std::holds_alternative<typename IndParam::NatContainer::t::Empty>(c.v())) {
    return 0;
  } else if (
      std::holds_alternative<typename IndParam::NatContainer::t::Single>(c.v())) {
    return 1;
  } else {
    return 2;
  }
}
