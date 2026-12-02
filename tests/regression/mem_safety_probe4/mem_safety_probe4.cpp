#include "mem_safety_probe4.h"

uint64_t MemSafetyProbe4::sum_through(
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l) {
  // Explicit stack for the non-tail recursion of sum_through.
  struct _call {
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> *l;
  };

  struct _after_sum_through {
    MemSafetyProbe4::tree t;
  };

  using _frame = std::variant<_call, _after_sum_through>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mynil>(l.v())) {
        _result = 0;
      } else {
        const auto &[t, xs] =
            std::get<MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mycons>(
                l.v());
        _stack.emplace_back(_after_sum_through{t});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [t] = std::move(std::get<_after_sum_through>(_popped));
      _stack.pop_back();
      _result = t.sum_values(_result);
    }
  }
  return _result;
}

uint64_t MemSafetyProbe4::add_through(
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l) {
  // Explicit stack for the non-tail recursion of add_through.
  struct _call {
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> *l;
  };

  struct _after_add_through {
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_add_through>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mynil>(l.v())) {
        _result = 0;
      } else {
        const auto &[t, xs] =
            std::get<MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mycons>(
                l.v());
        crane::fn<uint64_t(uint64_t)> f =
            [&](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
        _stack.emplace_back(_after_add_through{std::move(f)});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_add_through>(_popped));
      _stack.pop_back();
      _result = _result + f(UINT64_C(0));
    }
  }
  return _result;
}

uint64_t MemSafetyProbe4::double_partial(
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l) {
  // Explicit stack for the non-tail recursion of double_partial.
  struct _call {
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> *l;
  };

  struct _after_double_partial {
    crane::fn<uint64_t(uint64_t)> f;
    crane::fn<uint64_t(uint64_t)> g;
  };

  using _frame = std::variant<_call, _after_double_partial>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mynil>(l.v())) {
        _result = 0;
      } else {
        const auto &[t, xs] =
            std::get<MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mycons>(
                l.v());
        const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &xs_value = *xs;
        crane::fn<uint64_t(uint64_t)> f =
            [=, t = t](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
        crane::fn<uint64_t(uint64_t)> g =
            [&](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
        _stack.emplace_back(_after_double_partial{std::move(f), std::move(g)});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [f, g] = std::move(std::get<_after_double_partial>(_popped));
      _stack.pop_back();
      _result = f(_result) + g(UINT64_C(0));
    }
  }
  return _result;
}

uint64_t MemSafetyProbe4::weighted_sum(
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l, uint64_t w) {
  // Explicit stack for the non-tail recursion of weighted_sum.
  struct _call {
    uint64_t w;
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> *l;
  };

  struct _after_weighted_sum {
    uint64_t w;
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_weighted_sum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{w, &l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [w, l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mynil>(l.v())) {
        _result = 0;
      } else {
        const auto &[t, xs] =
            std::get<MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mycons>(
                l.v());
        const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &xs_value = *xs;
        crane::fn<uint64_t(uint64_t)> f =
            [=, t = t](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
        _stack.emplace_back(_after_weighted_sum{w, f});
        _stack.emplace_back(_call{f(UINT64_C(0)), xs.get()});
      }
    } else {
      auto [w, f] = std::move(std::get<_after_weighted_sum>(_popped));
      _stack.pop_back();
      _result = f(w) + _result;
    }
  }
  return _result;
}

MemSafetyProbe4::mylist<uint64_t> MemSafetyProbe4::transform_list(
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe4::mylist<uint64_t>> _root{};
  std::shared_ptr<MemSafetyProbe4::mylist<uint64_t>> *_write = nullptr;
  const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<
            MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mynil>(cur_l->v())) {
      auto _value = mylist<uint64_t>::mynil();
      (_write ? *(*_write = std::make_shared<MemSafetyProbe4::mylist<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[t, xs] =
          std::get<MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mycons>(
              cur_l->v());
      crane::fn<uint64_t(uint64_t)> f =
          [&](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
      auto _cell =
          MemSafetyProbe4::mylist<uint64_t>::Mycons(f(UINT64_C(0)), nullptr);
      MemSafetyProbe4::mylist<uint64_t> &_node = _write
          ? *(*_write = std::make_shared<MemSafetyProbe4::mylist<uint64_t>>(
                  std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write =
          &std::get<MemSafetyProbe4::mylist<uint64_t>::Mycons>(_node.v_mut()).a1;
      cur_l = xs.get();
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t MemSafetyProbe4::mysum(const MemSafetyProbe4::mylist<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of mysum.
  struct _call {
    const MemSafetyProbe4::mylist<uint64_t> *l;
  };

  struct _after_mysum {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_mysum>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe4::mylist<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<MemSafetyProbe4::mylist<uint64_t>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<MemSafetyProbe4::mylist<uint64_t>::Mycons>(l.v());
        _stack.emplace_back(_after_mysum{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_mysum>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe4::process_list(
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l) {
  // Explicit stack for the non-tail recursion of process_list.
  struct _call {
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> *l;
  };

  struct _after_process_list {
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_process_list>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mynil>(l.v())) {
        _result = 0;
      } else {
        const auto &[t, xs] =
            std::get<MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mycons>(
                l.v());
        const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &xs_value = *xs;
        crane::fn<uint64_t(uint64_t)> f =
            [=, t = t](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
        _stack.emplace_back(_after_process_list{std::move(f)});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_process_list>(_popped));
      _stack.pop_back();
      _result = apply_to(std::move(f), _result);
    }
  }
  return _result;
}

uint64_t MemSafetyProbe4::nested_apply(
    const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> &l, uint64_t base) {
  // Tail recursion as a loop.
  const MemSafetyProbe4::mylist<MemSafetyProbe4::tree> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<
            MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mynil>(cur_l->v())) {
      return base;
    } else {
      const auto &[t, xs] =
          std::get<MemSafetyProbe4::mylist<MemSafetyProbe4::tree>::Mycons>(
              cur_l->v());
      crane::fn<uint64_t(uint64_t)> f =
          [&](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
      base = f(base);
      cur_l = xs.get();
    }
  }
}
