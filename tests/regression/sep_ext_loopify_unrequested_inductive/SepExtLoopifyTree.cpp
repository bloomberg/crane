#include "SepExtLoopifyTree.h"
#include <atomic>

#include "SepExtLoopifyOps.h"

namespace SepExtLoopifyTree {
Tree::~Tree() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  if (std::holds_alternative<Leaf>(v_mut())) {
    return;
  }
  if (auto *_alt = std::get_if<Node>(&v_mut())) {
    if (!((_alt->a1 && _alt->a1.use_count() == 1) ||
          (_alt->a2 && _alt->a2.use_count() == 1))) {
      return;
    }
  }
  crane::small_vector<std::shared_ptr<Tree>> _stack = {};
  auto _drain = [&](variant_t &_v) {
    if (auto *_alt = std::get_if<Node>(&_v)) {
      if (_alt->a1 && _alt->a1.use_count() == 1) {
        _stack.push_back(std::move(_alt->a1));
      }
      if (_alt->a2 && _alt->a2.use_count() == 1) {
        _stack.push_back(std::move(_alt->a2));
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
} // namespace SepExtLoopifyTree
