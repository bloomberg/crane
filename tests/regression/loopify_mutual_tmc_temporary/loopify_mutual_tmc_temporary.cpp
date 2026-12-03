#include "loopify_mutual_tmc_temporary.h"

LoopifyMutualTmcTemporary::num
LoopifyMutualTmcTemporary::ea(const LoopifyMutualTmcTemporary::num &n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMutualTmcTemporary::num *n;
  };

  struct _call_eb_entry {
    LoopifyMutualTmcTemporary::num x;
    const LoopifyMutualTmcTemporary::num *n0;
  };

  struct _after_eb_entry {};

  using _frame = std::variant<_call, _call_eb_entry, _after_eb_entry>;
  LoopifyMutualTmcTemporary::num _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMutualTmcTemporary::num &n = *std::get<_call>(_popped).n;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualTmcTemporary::num::Z>(n.v())) {
        _result = num::z();
      } else {
        const auto &[m] = std::get<LoopifyMutualTmcTemporary::num::Su>(n.v());
        _stack.emplace_back(_after_eb_entry{});
        _stack.emplace_back(_call_eb_entry{
            [&]() {
              if (std::holds_alternative<LoopifyMutualTmcTemporary::num::Z>(
                      m->v())) {
                return num::z();
              }
              const auto &[k] =
                  std::get<LoopifyMutualTmcTemporary::num::Su>(m->v());
              return *k;
            }(),
            m.get()});
      }
    } else if (std::holds_alternative<_call_eb_entry>(_popped)) {
      const LoopifyMutualTmcTemporary::num &n0 =
          *std::get<_call_eb_entry>(_popped).n0;
      auto [x, _] = std::move(std::get<_call_eb_entry>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualTmcTemporary::num::Z>(n0.v())) {
        _result = std::move(x);
      } else {
        const auto &[m] = std::get<LoopifyMutualTmcTemporary::num::Su>(n0.v());
        _stack.emplace_back(_call{m.get()});
      }
    } else {
      _stack.pop_back();
      _result = num::su(std::move(_result));
    }
  }
  return _result;
}

LoopifyMutualTmcTemporary::num
LoopifyMutualTmcTemporary::eb(const LoopifyMutualTmcTemporary::num &n,
                              LoopifyMutualTmcTemporary::num x) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyMutualTmcTemporary::num> _root{};
  std::shared_ptr<LoopifyMutualTmcTemporary::num> *_write = nullptr;
  LoopifyMutualTmcTemporary::num cur_x = std::move(x);
  const LoopifyMutualTmcTemporary::num *cur_n = &n;
  while (true) {
    if (std::holds_alternative<LoopifyMutualTmcTemporary::num::Z>(cur_n->v())) {
      auto _value = std::move(cur_x);
      (_write ? *(*_write = std::make_shared<LoopifyMutualTmcTemporary::num>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[m] = std::get<LoopifyMutualTmcTemporary::num::Su>(cur_n->v());
    if (std::holds_alternative<LoopifyMutualTmcTemporary::num::Z>(m->v())) {
      auto _value = num::z();
      (_write ? *(*_write = std::make_shared<LoopifyMutualTmcTemporary::num>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[m0] = std::get<LoopifyMutualTmcTemporary::num::Su>(m->v());
    auto _cell = LoopifyMutualTmcTemporary::num::Su(nullptr);
    LoopifyMutualTmcTemporary::num &_node =
        _write ? *(*_write = std::make_shared<LoopifyMutualTmcTemporary::num>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<LoopifyMutualTmcTemporary::num::Su>(_node.v_mut()).n;
    cur_x = [&]() {
      if (std::holds_alternative<LoopifyMutualTmcTemporary::num::Z>(m0->v())) {
        return num::z();
      }
      const auto &[k] = std::get<LoopifyMutualTmcTemporary::num::Su>(m0->v());
      return *k;
    }();
    cur_n = m0.get();
  }
  return std::move(*_root);
}

LoopifyMutualTmcTemporary::num
LoopifyMutualTmcTemporary::da(LoopifyMutualTmcTemporary::Color c,
                              const LoopifyMutualTmcTemporary::num &n) {
  const LoopifyMutualTmcTemporary::num *cur_n = &n;
  while (const auto *s =
             std::get_if<LoopifyMutualTmcTemporary::num::Su>(&cur_n->v())) {
    const auto &[m] = *s;
    switch (c) {
    case Color::RED: {
      return db(*m);
    }
    case Color::GREEN: {
      return num::su(db(*m));
    }
    case Color::BLUE: {
      cur_n = m.get();
      c = Color::RED;
      break;
    }
    default:
      std::unreachable();
    }
  }
  return num::z();
}

LoopifyMutualTmcTemporary::num
LoopifyMutualTmcTemporary::db(const LoopifyMutualTmcTemporary::num &n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyMutualTmcTemporary::num> _root{};
  std::shared_ptr<LoopifyMutualTmcTemporary::num> *_write = nullptr;
  const LoopifyMutualTmcTemporary::num *cur_n = &n;
  while (true) {
    if (std::holds_alternative<LoopifyMutualTmcTemporary::num::Z>(cur_n->v())) {
      auto _value = num::su(num::z());
      (_write ? *(*_write = std::make_shared<LoopifyMutualTmcTemporary::num>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[m] = std::get<LoopifyMutualTmcTemporary::num::Su>(cur_n->v());
    LoopifyMutualTmcTemporary::Color c = Color::BLUE;
    if (std::holds_alternative<LoopifyMutualTmcTemporary::num::Z>(m->v())) {
      auto _value = num::z();
      (_write ? *(*_write = std::make_shared<LoopifyMutualTmcTemporary::num>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[m0] = std::get<LoopifyMutualTmcTemporary::num::Su>(m->v());
    switch (c) {
    case Color::RED: {
      cur_n = m0.get();
      continue;
      break;
    }
    case Color::GREEN: {
      auto _cell = LoopifyMutualTmcTemporary::num::Su(nullptr);
      LoopifyMutualTmcTemporary::num &_node =
          _write ? *(*_write = std::make_shared<LoopifyMutualTmcTemporary::num>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<LoopifyMutualTmcTemporary::num::Su>(_node.v_mut()).n;
      cur_n = m0.get();
      continue;
      break;
    }
    case Color::BLUE: {
      auto _value = da(Color::RED, *m0);
      (_write ? *(*_write = std::make_shared<LoopifyMutualTmcTemporary::num>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }
    default:
      std::unreachable();
    }
  }
  return std::move(*_root);
}

LoopifyMutualTmcTemporary::num LoopifyMutualTmcTemporary::of_nat(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyMutualTmcTemporary::num> _root{};
  std::shared_ptr<LoopifyMutualTmcTemporary::num> *_write = nullptr;
  while (n != 0) {
    auto _cell = LoopifyMutualTmcTemporary::num::Su(nullptr);
    LoopifyMutualTmcTemporary::num &_node =
        _write ? *(*_write = std::make_shared<LoopifyMutualTmcTemporary::num>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<LoopifyMutualTmcTemporary::num::Su>(_node.v_mut()).n;
    --n;
  }
  auto _value = num::z();
  (_write ? *(*_write = std::make_shared<LoopifyMutualTmcTemporary::num>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t
LoopifyMutualTmcTemporary::to_nat(const LoopifyMutualTmcTemporary::num &n) {
  std::size_t _pending = 0;
  const LoopifyMutualTmcTemporary::num *cur_n = &n;
  while (const auto *s =
             std::get_if<LoopifyMutualTmcTemporary::num::Su>(&cur_n->v())) {
    const auto &[m] = *s;
    ++_pending;
    cur_n = m.get();
  }
  return _pending;
}

uint64_t LoopifyMutualTmcTemporary::run_ea(uint64_t n) {
  return to_nat(ea(of_nat(n)));
}

uint64_t LoopifyMutualTmcTemporary::run_eb(uint64_t n, uint64_t x) {
  return to_nat(eb(of_nat(n), of_nat(x)));
}

uint64_t LoopifyMutualTmcTemporary::run_da(LoopifyMutualTmcTemporary::Color c,
                                           uint64_t n) {
  return to_nat(da(c, of_nat(n)));
}

uint64_t LoopifyMutualTmcTemporary::run_db(uint64_t n) {
  return to_nat(db(of_nat(n)));
}
