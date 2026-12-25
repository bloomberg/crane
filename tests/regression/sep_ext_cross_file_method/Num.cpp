#include "Num.h"
#include <atomic>

namespace Num {
Num::~Num() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  auto _next = [&](variant_t &_v) -> std::shared_ptr<Num> {
    if (auto *_alt = std::get_if<Succ>(&_v)) {
      if (_alt->n && _alt->n.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->n);
      }
    }
    return nullptr;
  };
  std::shared_ptr<Num> _cur = _next(v_mut());
  while (_cur) {
    _cur = _next(_cur->v_mut());
  }
}
} // namespace Num
