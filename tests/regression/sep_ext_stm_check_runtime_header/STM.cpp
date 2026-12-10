#include "STM.h"

namespace STM {
void check(bool b) {
  if (b) {
    return;
  }
  stm::retry<std::monostate>();
}
} // namespace STM
