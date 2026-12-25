#include "Datatypes.h"
#include <atomic>

namespace Datatypes {
Nat::~Nat() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
    if (auto *_alt = std::get_if<S>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    return nullptr;
  };
  std::shared_ptr<Nat> _cur = _next(v_mut());
  while (_cur) {
    _cur = _next(_cur->v_mut());
  }
}
} // namespace Datatypes
