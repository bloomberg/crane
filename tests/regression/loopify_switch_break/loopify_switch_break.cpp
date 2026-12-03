#include "loopify_switch_break.h"

uint64_t LoopifySwitchBreak::eval_ops(
    const List<std::pair<LoopifySwitchBreak::Tag, uint64_t>> &ops,
    uint64_t acc) {
  const List<std::pair<LoopifySwitchBreak::Tag, uint64_t>> *cur_ops = &ops;
  while (
      const auto *c =
          std::get_if<List<std::pair<LoopifySwitchBreak::Tag, uint64_t>>::Cons>(
              &cur_ops->v())) {
    const auto &[p, rest] = *c;
    const auto &[t, v] = p;
    switch (t) {
    case Tag::ADD: {
      acc = acc + v;
      cur_ops = rest.get();
      break;
    }
    case Tag::MUL: {
      acc = acc * v;
      cur_ops = rest.get();
      break;
    }
    case Tag::KEEP: {
      cur_ops = rest.get();
      break;
    }
    default:
      std::unreachable();
    }
  }
  return acc;
}

List<uint64_t> LoopifySwitchBreak::collect_ops(
    const List<std::pair<LoopifySwitchBreak::Tag, uint64_t>> &ops,
    uint64_t acc) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<std::pair<LoopifySwitchBreak::Tag, uint64_t>> *cur_ops = &ops;
  while (
      const auto *c =
          std::get_if<List<std::pair<LoopifySwitchBreak::Tag, uint64_t>>::Cons>(
              &cur_ops->v())) {
    const auto &[p, rest] = *c;
    const auto &[t, v] = p;
    switch (t) {
    case Tag::ADD: {
      auto _cell = List<uint64_t>::Cons(acc, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      acc = acc + v;
      cur_ops = rest.get();
      continue;
      break;
    }
    case Tag::MUL: {
      auto _cell = List<uint64_t>::Cons(acc, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      acc = acc * v;
      cur_ops = rest.get();
      continue;
      break;
    }
    case Tag::KEEP: {
      auto _cell = List<uint64_t>::Cons(acc, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_ops = rest.get();
      continue;
      break;
    }
    default:
      std::unreachable();
    }
  }
  auto _value = List<uint64_t>::cons(acc, List<uint64_t>::nil());
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t LoopifySwitchBreak::count_tag(
    LoopifySwitchBreak::Tag t,
    const List<std::pair<LoopifySwitchBreak::Tag, uint64_t>> &ops) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<std::pair<LoopifySwitchBreak::Tag, uint64_t>> *ops;
  };

  struct _after_count_tag {};

  struct _after_count_tag_in_pair {};

  struct _after_count_tag_in_pair_2 {};

  using _frame = std::variant<_call, _after_count_tag, _after_count_tag_in_pair,
                              _after_count_tag_in_pair_2>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&ops});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<std::pair<LoopifySwitchBreak::Tag, uint64_t>> &ops =
          *std::get<_call>(_popped).ops;
      _stack.pop_back();
      if (std::holds_alternative<
              List<std::pair<LoopifySwitchBreak::Tag, uint64_t>>::Nil>(ops.v())) {
        _result = 0;
      } else {
        const auto &[p, rest] =
            std::get<List<std::pair<LoopifySwitchBreak::Tag, uint64_t>>::Cons>(
                ops.v());
        const auto &[t_, _] = p;
        switch (t) {
        case Tag::ADD: {
          switch (t_) {
          case Tag::ADD: {
            _stack.emplace_back(_after_count_tag{});
            _stack.emplace_back(_call{rest.get()});
            break;
          }
          default: {
            _stack.emplace_back(_call{rest.get()});
          }
          }
          break;
        }
        case Tag::MUL: {
          switch (t_) {
          case Tag::MUL: {
            _stack.emplace_back(_after_count_tag_in_pair{});
            _stack.emplace_back(_call{rest.get()});
            break;
          }
          default: {
            _stack.emplace_back(_call{rest.get()});
          }
          }
          break;
        }
        case Tag::KEEP: {
          switch (t_) {
          case Tag::KEEP: {
            _stack.emplace_back(_after_count_tag_in_pair_2{});
            _stack.emplace_back(_call{rest.get()});
            break;
          }
          default: {
            _stack.emplace_back(_call{rest.get()});
          }
          }
          break;
        }
        default:
          std::unreachable();
        }
      }
    } else if (std::holds_alternative<_after_count_tag>(_popped)) {
      _stack.pop_back();
      ++_result;
    } else if (std::holds_alternative<_after_count_tag_in_pair>(_popped)) {
      _stack.pop_back();
      ++_result;
    } else {
      _stack.pop_back();
      ++_result;
    }
  }
  return _result;
}
