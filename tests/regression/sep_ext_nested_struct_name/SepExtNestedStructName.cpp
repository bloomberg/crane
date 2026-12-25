#include "SepExtNestedStructName.h"
#include <atomic>
#include <cstddef>

namespace SepExtNestedStructName {
Tree Tree::of(std::initializer_list<uint64_t> xs) {
  Tree l = Tree::leaf();
  for (auto &x : xs) {
    l = Tree::node(std::move(l), x);
  }
  return l;
}

Tree::~Tree() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  auto _next = [&](variant_t &_v) -> std::shared_ptr<Tree> {
    if (auto *_alt = std::get_if<Node>(&_v)) {
      if (_alt->a0 && _alt->a0.use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        return std::move(_alt->a0);
      }
    }
    return nullptr;
  };
  std::shared_ptr<Tree> _cur = _next(v_mut());
  while (_cur) {
    _cur = _next(_cur->v_mut());
  }
}

uint64_t Tree::depth() const {
  std::size_t _pending = 0;
  const Tree *cur = this;
  while (const auto *n = std::get_if<Tree::Node>(&cur->v())) {
    const auto &[t_, _] = *n;
    ++_pending;
    cur = t_.get();
  }
  return _pending;
}

const uint64_t total = sample.depth() + (UINT64_C(0) + 1);
} // namespace SepExtNestedStructName
