#include "mem_safety_probe7.h"

uint64_t MemSafetyProbe7::sum_list(const MemSafetyProbe7::mylist<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_list.
  struct _call {
    const MemSafetyProbe7::mylist<uint64_t> *l;
  };

  struct _after_sum_list {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_list>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe7::mylist<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<MemSafetyProbe7::mylist<uint64_t>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<MemSafetyProbe7::mylist<uint64_t>::Mycons>(l.v());
        _stack.emplace_back(_after_sum_list{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_list>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>>
MemSafetyProbe7::build_len_closures(const MemSafetyProbe7::mylist<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>>> _root{};
  std::shared_ptr<MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>>> *_write =
      nullptr;
  const MemSafetyProbe7::mylist<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe7::mylist<uint64_t>::Mynil>(
            cur_l->v())) {
      auto _value = mylist<crane::fn<uint64_t(std::monostate)>>::mynil();
      (_write ? *(*_write = std::make_shared<MemSafetyProbe7::mylist<
                      crane::fn<uint64_t(std::monostate)>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[_, xs] =
          std::get<MemSafetyProbe7::mylist<uint64_t>::Mycons>(cur_l->v());
      const MemSafetyProbe7::mylist<uint64_t> &xs_value = *xs;
      auto _cell =
          MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>>::Mycons(
              [=, xs_value = xs_value](std::monostate) {
                return xs_value.length();
              },
              nullptr);
      MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>> &_node =
          _write ? *(*_write =
                         std::make_shared<MemSafetyProbe7::mylist<
                             crane::fn<uint64_t(std::monostate)>>>(
                             std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write =
          &std::get<
              MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>>::Mycons>(
              _node.v_mut())
              .a1;
      cur_l = &xs_value;
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t MemSafetyProbe7::sum_fns(
    const MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>> &l) {
  // Explicit stack for the non-tail recursion of sum_fns.
  struct _call {
    const MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>> *l;
  };

  struct _after_sum_fns {
    crane::fn<uint64_t(std::monostate)> f;
  };

  using _frame = std::variant<_call, _after_sum_fns>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>> &l =
          *l_ptr;
      if (std::holds_alternative<MemSafetyProbe7::mylist<
              crane::fn<uint64_t(std::monostate)>>::Mynil>(l.v())) {
        _result = 0;
      } else {
        const auto &[f, rest] = std::get<MemSafetyProbe7::mylist<
            crane::fn<uint64_t(std::monostate)>>::Mycons>(l.v());
        _stack.emplace_back(_after_sum_fns{f});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_sum_fns>(_popped));
      _stack.pop_back();
      _result = f(std::monostate{}) + _result;
    }
  }
  return _result;
}

MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>>
MemSafetyProbe7::build_sum_closures(const MemSafetyProbe7::mylist<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>>> _root{};
  std::shared_ptr<MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>>> *_write =
      nullptr;
  const MemSafetyProbe7::mylist<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe7::mylist<uint64_t>::Mynil>(
            cur_l->v())) {
      auto _value = mylist<crane::fn<uint64_t(std::monostate)>>::mynil();
      (_write ? *(*_write = std::make_shared<MemSafetyProbe7::mylist<
                      crane::fn<uint64_t(std::monostate)>>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[_, xs] =
          std::get<MemSafetyProbe7::mylist<uint64_t>::Mycons>(cur_l->v());
      const MemSafetyProbe7::mylist<uint64_t> &xs_value = *xs;
      auto _cell =
          MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>>::Mycons(
              [=, xs_value = xs_value](std::monostate) {
                return sum_list(xs_value);
              },
              nullptr);
      MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>> &_node =
          _write ? *(*_write =
                         std::make_shared<MemSafetyProbe7::mylist<
                             crane::fn<uint64_t(std::monostate)>>>(
                             std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write =
          &std::get<
              MemSafetyProbe7::mylist<crane::fn<uint64_t(std::monostate)>>::Mycons>(
              _node.v_mut())
              .a1;
      cur_l = &xs_value;
      continue;
    }
  }
  return std::move(*_root);
}

MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe7::build_accum_closures(
    const MemSafetyProbe7::mylist<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>>> _root{};
  std::shared_ptr<MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>>> *_write =
      nullptr;
  const MemSafetyProbe7::mylist<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe7::mylist<uint64_t>::Mynil>(
            cur_l->v())) {
      auto _value = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
      (_write ? *(*_write = std::make_shared<
                      MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<MemSafetyProbe7::mylist<uint64_t>::Mycons>(cur_l->v());
      const MemSafetyProbe7::mylist<uint64_t> &xs_value = *xs;
      auto _cell =
          MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
              [=, xs_value = xs_value](uint64_t n) {
                return x + sum_list(xs_value) + n;
              },
              nullptr);
      MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>> &_node = _write
          ? *(*_write = std::make_shared<
                  MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>>>(
                  std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write =
          &std::get<
              MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
              _node.v_mut())
              .a1;
      cur_l = &xs_value;
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t MemSafetyProbe7::apply_all(
    const MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>> &l,
    uint64_t x) {
  // Explicit stack for the non-tail recursion of apply_all.
  struct _call {
    const MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>> *l;
  };

  struct _after_apply_all {
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_apply_all>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
              l.v())) {
        _result = x;
      } else {
        const auto &[f, rest] = std::get<
            MemSafetyProbe7::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            l.v());
        _stack.emplace_back(_after_apply_all{f});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_apply_all>(_popped));
      _stack.pop_back();
      _result = f(_result);
    }
  }
  return _result;
}

MemSafetyProbe7::mylist<uint64_t> MemSafetyProbe7::make_nat_list(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe7::mylist<uint64_t>> _root{};
  std::shared_ptr<MemSafetyProbe7::mylist<uint64_t>> *_write = nullptr;
  while (n != 0) {
    auto _cell = MemSafetyProbe7::mylist<uint64_t>::Mycons(n, nullptr);
    MemSafetyProbe7::mylist<uint64_t> &_node = _write
        ? *(*_write = std::make_shared<MemSafetyProbe7::mylist<uint64_t>>(
                std::move(_cell)))
        : _root.emplace(std::move(_cell));
    _write =
        &std::get<MemSafetyProbe7::mylist<uint64_t>::Mycons>(_node.v_mut()).a1;
    --n;
    continue;
  }
  auto _value = mylist<uint64_t>::mynil();
  (_write ? *(*_write = std::make_shared<MemSafetyProbe7::mylist<uint64_t>>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
