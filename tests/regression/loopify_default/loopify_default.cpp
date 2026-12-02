#include "loopify_default.h"

List<uint64_t> LoopifyDefault::merge_steps(uint64_t n, const List<uint64_t> &xs,
                                           const List<uint64_t> &ys) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_ys = &ys;
  const List<uint64_t> *cur_xs = &xs;
  while (true) {
    if (n == 0) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
        auto _value = *cur_ys;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        auto _value = *cur_xs;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
    } else {
      uint64_t n_ = n - 1;
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
        auto _value = *cur_ys;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, xs_] = std::get<List<uint64_t>::Cons>(cur_xs->v());
        if (std::holds_alternative<List<uint64_t>::Nil>(cur_ys->v())) {
          auto _value = *cur_xs;
          (_write ? *(*_write =
                          std::make_shared<List<uint64_t>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[y, ys_] = std::get<List<uint64_t>::Cons>(cur_ys->v());
          switch ((x < y ? Comparison::LT
                         : (y < x ? Comparison::GT : Comparison::EQ))) {
          case Comparison::GT: {
            auto _cell = List<uint64_t>::Cons(y, nullptr);
            List<uint64_t> &_node =
                _write ? *(*_write = std::make_shared<List<uint64_t>>(
                               std::move(_cell)))
                       : _root.emplace(std::move(_cell));
            _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
            cur_ys = ys_.get();
            cur_xs = &*cur_xs;
            n = n_;
            continue;
            break;
          }
          default: {
            auto _cell = List<uint64_t>::Cons(x, nullptr);
            List<uint64_t> &_node =
                _write ? *(*_write = std::make_shared<List<uint64_t>>(
                               std::move(_cell)))
                       : _root.emplace(std::move(_cell));
            _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
            cur_ys = &*cur_ys;
            cur_xs = xs_.get();
            n = n_;
            continue;
          }
          }
        }
      }
    }
  }
  return std::move(*_root);
}

uint64_t LoopifyDefault::sum(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_sum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[x, r] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_sum{x});
        _stack.emplace_back(_call{r.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

uint64_t LoopifyDefault::len(const List<uint64_t> &l) {
  // Loop replaces the recursion; _pending counts the calls still to finish.
  std::size_t _pending = 0;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      uint64_t _result = 0;
      while (_pending != 0) {
        ++_result;
        --_pending;
      }
      return _result;
    } else {
      const auto &[_, r] = std::get<List<uint64_t>::Cons>(cur_l->v());
      ++_pending;
      cur_l = r.get();
    }
  }
}
