#include "loopify_tmc.h"

LoopifyTmc::list<uint64_t> LoopifyTmc::range(uint64_t lo, uint64_t hi) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyTmc::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyTmc::list<uint64_t>> *_write = nullptr;
  while (true) {
    if (hi == 0) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyTmc::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t hi_ = hi - 1;
    if (lo <= hi_) {
      auto _cell = LoopifyTmc::list<uint64_t>::Cons(hi_, nullptr);
      LoopifyTmc::list<uint64_t> &_node =
          _write ? *(*_write = std::make_shared<LoopifyTmc::list<uint64_t>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<LoopifyTmc::list<uint64_t>::Cons>(_node.v_mut()).l;
      hi = hi_;
      continue;
    } else {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyTmc::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
  }
  return std::move(*_root);
}

LoopifyTmc::list<uint64_t>
LoopifyTmc::prefix_sums(uint64_t acc, const LoopifyTmc::list<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyTmc::list<uint64_t>> _root{};
  std::shared_ptr<LoopifyTmc::list<uint64_t>> *_write = nullptr;
  const LoopifyTmc::list<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<LoopifyTmc::list<uint64_t>::Nil>(cur_l->v())) {
      auto _value = list<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<LoopifyTmc::list<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<LoopifyTmc::list<uint64_t>::Cons>(cur_l->v());
      uint64_t s = acc + x;
      auto _cell = LoopifyTmc::list<uint64_t>::Cons(s, nullptr);
      LoopifyTmc::list<uint64_t> &_node =
          _write ? *(*_write = std::make_shared<LoopifyTmc::list<uint64_t>>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<LoopifyTmc::list<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      acc = s;
      continue;
    }
  }
  return std::move(*_root);
}
