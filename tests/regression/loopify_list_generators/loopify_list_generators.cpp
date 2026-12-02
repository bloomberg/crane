#include "loopify_list_generators.h"

List<uint64_t> LoopifyListGenerators::cycle_fuel(uint64_t fuel, uint64_t n,
                                                 const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of cycle_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_cycle_fuel {};

  using _frame = std::variant<_call, _after_cycle_fuel>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{n, fuel});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n, fuel] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (fuel == 0) {
        _result = List<uint64_t>::nil();
      } else {
        uint64_t fuel_ = fuel - 1;
        if (n == 0) {
          _result = List<uint64_t>::nil();
        } else {
          uint64_t n_ = n - 1;
          if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
            _result = List<uint64_t>::nil();
          } else {
            _stack.emplace_back(_after_cycle_fuel{});
            _stack.emplace_back(_call{n_, fuel_});
          }
        }
      }
    } else {
      _stack.pop_back();
      _result = l.app(std::move(_result));
    }
  }
  return _result;
}

List<uint64_t> LoopifyListGenerators::cycle(uint64_t n,
                                            const List<uint64_t> &l) {
  return cycle_fuel(n * l.length(), n, l);
}

List<uint64_t> LoopifyListGenerators::range(uint64_t start, uint64_t count) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  while (count != 0) {
    auto _cell = List<uint64_t>::Cons(start, nullptr);
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    --count;
    ++start;
    continue;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<uint64_t> LoopifyListGenerators::replicate_elem(uint64_t n, uint64_t x) {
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
    continue;
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<uint64_t> LoopifyListGenerators::replicate_each(uint64_t n,
                                                     const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of replicate_each.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_replicate_each {
    List<uint64_t> reps;
  };

  using _frame = std::variant<_call, _after_replicate_each>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_replicate_each{replicate_elem(n, x)});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [reps] = std::move(std::get<_after_replicate_each>(_popped));
      _stack.pop_back();
      _result = reps.app(std::move(_result));
    }
  }
  return _result;
}

List<std::pair<uint64_t, uint64_t>>
LoopifyListGenerators::enumerate_aux(uint64_t idx, const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::pair<uint64_t, uint64_t>>> _root{};
  std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
          std::make_pair(idx, x), nullptr);
      List<std::pair<uint64_t, uint64_t>> &_node = _write
          ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                  std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write =
          &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      ++idx;
      continue;
    }
  }
  return std::move(*_root);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyListGenerators::enumerate(const List<uint64_t> &l) {
  return enumerate_aux(0, l);
}
