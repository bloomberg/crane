#include "loopify_name_hygiene.h"

uint64_t LoopifyNameHygiene::depth(const LoopifyNameHygiene::Frame_ &f) {
  std::size_t _pending = 0;
  const LoopifyNameHygiene::Frame_ *cur_f = &f;
  while (true) {
    if (std::holds_alternative<LoopifyNameHygiene::Frame_::Enter_>(cur_f->v())) {
      const auto &[n] =
          std::get<LoopifyNameHygiene::Frame_::Enter_>(cur_f->v());
      return n + _pending;
    } else {
      const auto &[g] =
          std::get<LoopifyNameHygiene::Frame_::Resume_Cons_>(cur_f->v());
      ++_pending;
      cur_f = g.get();
    }
  }
}

LoopifyNameHygiene::Frame_ LoopifyNameHygiene::mk(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyNameHygiene::Frame_> _root{};
  std::shared_ptr<LoopifyNameHygiene::Frame_> *_write = nullptr;
  while (n != 0) {
    auto _cell = LoopifyNameHygiene::Frame_::Resume_Cons_(nullptr);
    LoopifyNameHygiene::Frame_ &_node = _write
        ? *(*_write =
                std::make_shared<LoopifyNameHygiene::Frame_>(std::move(_cell)))
        : _root.emplace(std::move(_cell));
    _write =
        &std::get<LoopifyNameHygiene::Frame_::Resume_Cons_>(_node.v_mut()).a0;
    --n;
  }
  auto _value = Frame_::enter_(1);
  (_write ? *(*_write = std::make_shared<LoopifyNameHygiene::Frame_>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t LoopifyNameHygiene::locals(uint64_t n) {
  std::size_t _pending = 0;
  while (n != 0) {
    ++_pending;
    --n;
  }
  return stack_ + result_ + self_ + _pending;
}
