#include "loopify_list_generation.h"

List<uint64_t> LoopifyListGeneration::replicate(uint64_t n, uint64_t x) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (n != 0) {
    auto _cell = List<uint64_t>::Cons(x, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    --n;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<uint64_t> LoopifyListGeneration::stutter(const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
    const auto &[x, xs] = *c;
    auto _cell = List<uint64_t>::Cons(
        x, std::make_shared<List<uint64_t>>(List<uint64_t>::Cons(x, nullptr)));
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<List<uint64_t>::Cons>(
            std::get<List<uint64_t>::Cons>(_node.v_mut()).l->v_mut())
            .l;
    cur_l = xs.get();
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<uint64_t> LoopifyListGeneration::cycle(uint64_t n,
                                            const List<uint64_t> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t n;
  };

  struct _after_cycle {};

  using _frame = std::variant<_call, _after_cycle>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t n_ = n - 1;
        _stack.emplace_back(_after_cycle{});
        _stack.emplace_back(_call{n_});
      }
    } else {
      _stack.pop_back();
      _result = l.app(std::move(_result));
    }
  }
  return _result;
}

List<uint64_t> LoopifyListGeneration::iterate(uint64_t n, uint64_t x) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (n != 0) {
    auto _cell = List<uint64_t>::Cons(x, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    ++x;
    --n;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<uint64_t> LoopifyListGeneration::replicate_list(
    const List<std::pair<uint64_t, uint64_t>> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<std::pair<uint64_t, uint64_t>> *l;
  };

  struct _after_replicate_list {
    List<uint64_t> rep;
  };

  using _frame = std::variant<_call, _after_replicate_list>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<std::pair<uint64_t, uint64_t>> &l =
          *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
              l.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[p, rest] =
            std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(l.v());
        const auto &[n, x] = p;
        _stack.emplace_back(_after_replicate_list{replicate(n, x)});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [rep] = std::move(std::get<_after_replicate_list>(_popped));
      _stack.pop_back();
      _result = rep.app(std::move(_result));
    }
  }
  return _result;
}

List<uint64_t> LoopifyListGeneration::repeat_with_sep(uint64_t sep, uint64_t n,
                                                      uint64_t x) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (true) {
    if (n == 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t n_ = n - 1;
    if (n_ == 0) {
      auto _value = List<uint64_t>::cons(x, List<uint64_t>::nil());
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    auto _cell =
        List<uint64_t>::Cons(x, std::make_shared<List<uint64_t>>(
                                    List<uint64_t>::Cons(sep, nullptr)));
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<List<uint64_t>::Cons>(
            std::get<List<uint64_t>::Cons>(_node.v_mut()).l->v_mut())
            .l;
    n = n_;
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyListGeneration::range(uint64_t start, uint64_t len) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (len != 0) {
    auto _cell = List<uint64_t>::Cons(start, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    --len;
    ++start;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
