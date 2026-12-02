#include "loopify_generators.h"

List<uint64_t> LoopifyGenerators::cycle(uint64_t n, const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of cycle.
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
        uint64_t m = n - 1;
        _stack.emplace_back(_after_cycle{});
        _stack.emplace_back(_call{m});
      }
    } else {
      _stack.pop_back();
      _result = l.app(std::move(_result));
    }
  }
  return _result;
}

List<std::pair<uint64_t, uint64_t>>
LoopifyGenerators::zip_longest_aux(const List<uint64_t> &l1,
                                   const List<uint64_t> &l2, uint64_t default_,
                                   uint64_t fuel) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::pair<uint64_t, uint64_t>>> _root{};
  std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> *_write = nullptr;
  List<uint64_t> cur_l2 = l2;
  List<uint64_t> cur_l1 = l1;
  while (true) {
    if (fuel == 0) {
      auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t f = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1.v())) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2.v())) {
        auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                            std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2.v());
        auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
            std::make_pair(default_, y), nullptr);
        List<std::pair<uint64_t, uint64_t>> &_node = _write
            ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                    std::move(_cell)))
            : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
        fuel = f;
        cur_l2 = List<uint64_t>(*ys);
        cur_l1 = List<uint64_t>::nil();
        continue;
      }
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1.v());
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2.v())) {
        auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
            std::make_pair(x, default_), nullptr);
        List<std::pair<uint64_t, uint64_t>> &_node = _write
            ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                    std::move(_cell)))
            : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
        fuel = f;
        cur_l2 = List<uint64_t>::nil();
        cur_l1 = List<uint64_t>(*xs);
        continue;
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2.v());
        auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
            std::make_pair(x, y), nullptr);
        List<std::pair<uint64_t, uint64_t>> &_node = _write
            ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                    std::move(_cell)))
            : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
        fuel = f;
        cur_l2 = List<uint64_t>(*ys);
        cur_l1 = List<uint64_t>(*xs);
        continue;
      }
    }
  }
  return std::move(*_root);
}

uint64_t LoopifyGenerators::len_impl(const List<uint64_t> &l) {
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
      const auto &[_, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      ++_pending;
      cur_l = xs.get();
    }
  }
}

List<std::pair<uint64_t, uint64_t>>
LoopifyGenerators::zip_longest(const List<uint64_t> &l1,
                               const List<uint64_t> &l2, uint64_t default_) {
  return zip_longest_aux(l1, l2, default_, len_impl(l1) + len_impl(l2));
}

List<uint64_t> LoopifyGenerators::build_list_fuel(uint64_t fuel, uint64_t n) {
  // Explicit stack for the non-tail recursion of build_list_fuel.
  struct _call {
    uint64_t n;
    uint64_t fuel;
  };

  struct _after_build_list_fuel {
    uint64_t n_;
  };

  using _frame = std::variant<_call, _after_build_list_fuel>;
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
        uint64_t f = fuel - 1;
        if (n == 0) {
          _result = List<uint64_t>::nil();
        } else {
          uint64_t n_ = n - 1;
          if (n_ == 0) {
            _result = List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil());
          } else {
            uint64_t half = n_ / 2;
            _stack.emplace_back(_after_build_list_fuel{n_});
            _stack.emplace_back(_call{half, f});
          }
        }
      }
    } else {
      auto [n_] = std::move(std::get<_after_build_list_fuel>(_popped));
      _stack.pop_back();
      List<uint64_t> half_result = std::move(_result);
      _result = half_result.app(List<uint64_t>::cons(n_, half_result));
    }
  }
  return _result;
}

List<uint64_t> LoopifyGenerators::build_list(uint64_t n) {
  return build_list_fuel(100, n);
}

List<uint64_t> LoopifyGenerators::take(uint64_t n, const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      if (n == 0) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      }
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l = xs.get();
      n = std::sub_sat(n, UINT64_C(1));
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyGenerators::repeat(uint64_t x, uint64_t n) {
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

List<uint64_t> LoopifyGenerators::replicate_single(uint64_t x, uint64_t n) {
  return repeat(x, n);
}

List<uint64_t> LoopifyGenerators::replicate_each(uint64_t n,
                                                 const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of replicate_each.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_replicate_each {
    uint64_t x;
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
        _stack.emplace_back(_after_replicate_each{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_replicate_each>(_popped));
      _stack.pop_back();
      _result = replicate_single(x, n).app(std::move(_result));
    }
  }
  return _result;
}
