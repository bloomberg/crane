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
      }
      const auto &[x, xs_] = std::get<List<uint64_t>::Cons>(cur_xs->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_ys->v())) {
        auto _value = *cur_xs;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      const auto &[y, ys_] = std::get<List<uint64_t>::Cons>(cur_ys->v());
      switch (
          (x < y ? Comparison::LT
                 : (y < x ? Comparison::GT : Comparison::EQ))) {
      case Comparison::GT: {
        auto _cell = List<uint64_t>::Cons(y, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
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
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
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
  return std::move(*_root);
}

uint64_t LoopifyDefault::sum(const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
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
      const List<uint64_t> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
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
  std::size_t _pending = 0;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[_, r] = *c;
    ++_pending;
    cur_l = r.get();
  }
  return _pending;
}
