#include "SeparateNestedLowercaseName.h"
#include <atomic>

#include "Datatypes.h"

namespace SeparateNestedLowercaseName {
Q::~Q() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  crane::small_vector<std::shared_ptr<Q>> _stack = {};
  auto _drain = [&](variant_t &_v) {
    if (auto *_alt = std::get_if<QNode>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        crane::small_vector<std::shared_ptr<Datatypes::List<F_<Q>>>> _hw1;
        if (auto *_ha7 = std::get_if<Datatypes::List<F_<Q>>::Cons>(
                &_alt->a0->r_items.v_mut())) {
          if (auto *_ha9 = std::get_if<F_<Q>::FNode>(&_ha7->a.v_mut())) {
            _stack.push_back(std::make_shared<Q>(std::move(_ha9->a0)));
          }
          _hw1.push_back(std::move(_ha7->l));
        }
        while (!_hw1.empty()) {
          auto _hw1p = std::move(_hw1.back());
          _hw1.pop_back();
          if (!_hw1p || _hw1p.use_count() != 1) {
            continue;
          }
          std::atomic_thread_fence(std::memory_order_acquire);
          auto &_hw1e = *_hw1p;
          if (auto *_ha3 =
                  std::get_if<Datatypes::List<F_<Q>>::Cons>(&_hw1e.v_mut())) {
            if (auto *_ha5 = std::get_if<F_<Q>::FNode>(&_ha3->a.v_mut())) {
              _stack.push_back(std::make_shared<Q>(std::move(_ha5->a0)));
            }
            _hw1.push_back(std::move(_ha3->l));
          }
        }
        _alt->a0.reset();
      }
    }
  };
  _drain(v_mut());
  while (!_stack.empty()) {
    auto _cur = std::move(_stack.back());
    _stack.pop_back();
    if (_cur.use_count() == 1) {
      std::atomic_thread_fence(std::memory_order_acquire);
      _drain(_cur->v_mut());
    }
  }
}

uint64_t Q::count() const {
  const auto &[r] = std::get<Q::QNode>(this->v());
  return r->r_items.length();
}
} // namespace SeparateNestedLowercaseName
