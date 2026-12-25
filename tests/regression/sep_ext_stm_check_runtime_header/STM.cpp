#include "STM.h"
#include <stm_adapter.h>
#include <variant>

namespace STM {
void check(bool b) {
  if (b) {
    return;
  }
  stm::retry<std::monostate>();
}
} // namespace STM
