#include "loopify_tmc_switch_base.h"

LoopifyTmcSwitchBase::num
LoopifyTmcSwitchBase::f(LoopifyTmcSwitchBase::Color c,
                        const LoopifyTmcSwitchBase::num &n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyTmcSwitchBase::num> _root{};
  std::shared_ptr<LoopifyTmcSwitchBase::num> *_write = nullptr;
  const LoopifyTmcSwitchBase::num *cur_n = &n;
  while (const auto *s =
             std::get_if<LoopifyTmcSwitchBase::num::Su>(&cur_n->v())) {
    const auto &[m] = *s;
    switch (c) {
    case Color::RED: {
      cur_n = m.get();
      c = Color::GREEN;
      continue;
      break;
    }
    case Color::GREEN: {
      auto _cell = LoopifyTmcSwitchBase::num::Su(nullptr);
      LoopifyTmcSwitchBase::num &_node = _write
          ? *(*_write =
                  std::make_shared<LoopifyTmcSwitchBase::num>(std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write = &std::get<LoopifyTmcSwitchBase::num::Su>(_node.v_mut()).n;
      cur_n = m.get();
      c = Color::BLUE;
      continue;
      break;
    }
    case Color::BLUE: {
      if (std::holds_alternative<LoopifyTmcSwitchBase::num::Z>(m->v())) {
        auto _value = num::su(num::su(num::z()));
        (_write ? *(*_write = std::make_shared<LoopifyTmcSwitchBase::num>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        return std::move(*_root);
      }
      cur_n = m.get();
      c = Color::RED;
      continue;
      break;
    }
    default:
      std::unreachable();
    }
  }
  auto _value = num::z();
  (_write ? *(*_write = std::make_shared<LoopifyTmcSwitchBase::num>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

LoopifyTmcSwitchBase::num LoopifyTmcSwitchBase::of_nat(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyTmcSwitchBase::num> _root{};
  std::shared_ptr<LoopifyTmcSwitchBase::num> *_write = nullptr;
  while (n != 0) {
    auto _cell = LoopifyTmcSwitchBase::num::Su(nullptr);
    LoopifyTmcSwitchBase::num &_node =
        _write ? *(*_write = std::make_shared<LoopifyTmcSwitchBase::num>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<LoopifyTmcSwitchBase::num::Su>(_node.v_mut()).n;
    --n;
  }
  auto _value = num::z();
  (_write ? *(*_write = std::make_shared<LoopifyTmcSwitchBase::num>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t LoopifyTmcSwitchBase::to_nat(const LoopifyTmcSwitchBase::num &n) {
  std::size_t _pending = 0;
  const LoopifyTmcSwitchBase::num *cur_n = &n;
  while (const auto *s =
             std::get_if<LoopifyTmcSwitchBase::num::Su>(&cur_n->v())) {
    const auto &[m] = *s;
    ++_pending;
    cur_n = m.get();
  }
  return _pending;
}

uint64_t LoopifyTmcSwitchBase::run_f(LoopifyTmcSwitchBase::Color c,
                                     uint64_t n) {
  return to_nat(f(c, of_nat(n)));
}
