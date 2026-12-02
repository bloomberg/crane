#include "tmc_value_root.h"

TmcValueRoot::lst TmcValueRoot::range(uint64_t start, uint64_t count) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<TmcValueRoot::lst> _root{};
  std::shared_ptr<TmcValueRoot::lst> *_write = nullptr;
  while (count != 0) {
    auto _cell = TmcValueRoot::lst::Cons(start, nullptr);
    TmcValueRoot::lst &_node =
        _write ? *(*_write =
                       std::make_shared<TmcValueRoot::lst>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<TmcValueRoot::lst::Cons>(_node.v_mut()).l;
    --count;
    ++start;
    continue;
  }
  auto _value = lst::nil();
  (_write ? *(*_write = std::make_shared<TmcValueRoot::lst>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

TmcValueRoot::lst TmcValueRoot::app(const TmcValueRoot::lst &xs,
                                    TmcValueRoot::lst ys) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<TmcValueRoot::lst> _root{};
  std::shared_ptr<TmcValueRoot::lst> *_write = nullptr;
  const TmcValueRoot::lst *cur_xs = &xs;
  while (true) {
    if (std::holds_alternative<TmcValueRoot::lst::Nil>(cur_xs->v())) {
      auto _value = std::move(ys);
      (_write ? *(*_write =
                      std::make_shared<TmcValueRoot::lst>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, r] = std::get<TmcValueRoot::lst::Cons>(cur_xs->v());
      auto _cell = TmcValueRoot::lst::Cons(x, nullptr);
      TmcValueRoot::lst &_node =
          _write ? *(*_write =
                         std::make_shared<TmcValueRoot::lst>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<TmcValueRoot::lst::Cons>(_node.v_mut()).l;
      cur_xs = r.get();
      continue;
    }
  }
  return std::move(*_root);
}

TmcValueRoot::lst TmcValueRoot::stutter(const TmcValueRoot::lst &xs) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<TmcValueRoot::lst> _root{};
  std::shared_ptr<TmcValueRoot::lst> *_write = nullptr;
  const TmcValueRoot::lst *cur_xs = &xs;
  while (true) {
    if (std::holds_alternative<TmcValueRoot::lst::Nil>(cur_xs->v())) {
      auto _value = lst::nil();
      (_write ? *(*_write =
                      std::make_shared<TmcValueRoot::lst>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, r] = std::get<TmcValueRoot::lst::Cons>(cur_xs->v());
      auto _cell =
          TmcValueRoot::lst::Cons(x, std::make_shared<TmcValueRoot::lst>(
                                         TmcValueRoot::lst::Cons(x, nullptr)));
      TmcValueRoot::lst &_node =
          _write ? *(*_write =
                         std::make_shared<TmcValueRoot::lst>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write =
          &std::get<TmcValueRoot::lst::Cons>(
              std::get<TmcValueRoot::lst::Cons>(_node.v_mut()).l->v_mut())
              .l;
      cur_xs = r.get();
      continue;
    }
  }
  return std::move(*_root);
}
