#include "mem_safety_probe5.h"

uint64_t MemSafetyProbe5::sum_left_vals(
    const MemSafetyProbe5::mylist<MemSafetyProbe5::tree> &l) {
  // Explicit stack for the non-tail recursion of sum_left_vals.
  struct _call {
    const MemSafetyProbe5::mylist<MemSafetyProbe5::tree> *l;
  };

  struct _after_sum_left_vals {
    MemSafetyProbe5::tree t;
  };

  using _frame = std::variant<_call, _after_sum_left_vals>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe5::mylist<MemSafetyProbe5::tree> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe5::mylist<MemSafetyProbe5::tree>::Mynil>(l.v())) {
        _result = 0;
      } else {
        const auto &[t, xs] =
            std::get<MemSafetyProbe5::mylist<MemSafetyProbe5::tree>::Mycons>(
                l.v());
        _stack.emplace_back(_after_sum_left_vals{t});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [t] = std::move(std::get<_after_sum_left_vals>(_popped));
      _stack.pop_back();
      _result = t.get_left_val(_result);
    }
  }
  return _result;
}

MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe5::build_getters(
    const MemSafetyProbe5::mylist<MemSafetyProbe5::tree> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>> _root{};
  std::shared_ptr<MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>> *_write =
      nullptr;
  const MemSafetyProbe5::mylist<MemSafetyProbe5::tree> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<
            MemSafetyProbe5::mylist<MemSafetyProbe5::tree>::Mynil>(cur_l->v())) {
      auto _value = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
      (_write ? *(*_write = std::make_shared<
                      MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[t, xs] =
          std::get<MemSafetyProbe5::mylist<MemSafetyProbe5::tree>::Mycons>(
              cur_l->v());
      const MemSafetyProbe5::mylist<MemSafetyProbe5::tree> &xs_value = *xs;
      auto _cell =
          MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
              [=, t = t](uint64_t _x0) -> uint64_t {
                return t.get_left_val(_x0);
              },
              nullptr);
      MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>> &_node = _write
          ? *(*_write = std::make_shared<
                  MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>>(
                  std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write =
          &std::get<
              MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
              _node.v_mut())
              .a1;
      cur_l = &xs_value;
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t MemSafetyProbe5::apply_all(
    const MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>> &l,
    uint64_t x) {
  // Explicit stack for the non-tail recursion of apply_all.
  struct _call {
    const MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>> *l;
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
      const MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
              l.v())) {
        _result = x;
      } else {
        const auto &[f, xs] = std::get<
            MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            l.v());
        _stack.emplace_back(_after_apply_all{f});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_apply_all>(_popped));
      _stack.pop_back();
      _result = f(_result);
    }
  }
  return _result;
}

MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe5::collect_left_vals(
    MemSafetyProbe5::tree t,
    MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>> acc) {
  // Explicit stack for the non-tail recursion of collect_left_vals.
  struct _call {
    MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>> acc;
    MemSafetyProbe5::tree t;
  };

  struct _after_first_collect_left_vals {
    std::shared_ptr<MemSafetyProbe5::tree> l;
  };

  using _frame = std::variant<_call, _after_first_collect_left_vals>;
  MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{std::move(acc), std::move(t)});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [acc, t] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<MemSafetyProbe5::tree::Leaf>(t.v_mut())) {
        _result = std::move(acc);
      } else {
        auto &[l, _, r] = std::get<MemSafetyProbe5::tree::Node>(t.v_mut());
        const MemSafetyProbe5::tree &l_value = *l;
        const MemSafetyProbe5::tree &r_value = *r;
        _stack.emplace_back(_after_first_collect_left_vals{l});
        _stack.emplace_back(_call{
            mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
                [=](uint64_t _x0) -> uint64_t { return t.get_left_val(_x0); },
                std::move(acc)),
            r_value});
      }
    } else {
      auto [l] = std::move(std::get<_after_first_collect_left_vals>(_popped));
      _stack.pop_back();
      const MemSafetyProbe5::tree &l_value = *l;
      _stack.emplace_back(_call{std::move(_result), std::move(l_value)});
    }
  }
  return _result;
}

MemSafetyProbe5::mylist<MemSafetyProbe5::tree>
MemSafetyProbe5::make_tree_list(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe5::mylist<MemSafetyProbe5::tree>> _root{};
  std::shared_ptr<MemSafetyProbe5::mylist<MemSafetyProbe5::tree>> *_write =
      nullptr;
  while (n != 0) {
    auto _cell = MemSafetyProbe5::mylist<MemSafetyProbe5::tree>::Mycons(
        tree::node(tree::node(tree::leaf(), n, tree::leaf()), n * 2,
                   tree::leaf()),
        nullptr);
    MemSafetyProbe5::mylist<MemSafetyProbe5::tree> &_node =
        _write ? *(*_write = std::make_shared<
                       MemSafetyProbe5::mylist<MemSafetyProbe5::tree>>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<MemSafetyProbe5::mylist<MemSafetyProbe5::tree>::Mycons>(
            _node.v_mut())
            .a1;
    --n;
    continue;
  }
  auto _value = mylist<MemSafetyProbe5::tree>::mynil();
  (_write ? *(*_write = std::make_shared<
                  MemSafetyProbe5::mylist<MemSafetyProbe5::tree>>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t MemSafetyProbe5::sum_getters(
    const MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>> &l,
    uint64_t x) {
  // Explicit stack for the non-tail recursion of sum_getters.
  struct _call {
    const MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>> *l;
  };

  struct _after_sum_getters {
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_sum_getters>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[f, xs] = std::get<
            MemSafetyProbe5::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            l.v());
        _stack.emplace_back(_after_sum_getters{f});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_sum_getters>(_popped));
      _stack.pop_back();
      _result = f(x) + _result;
    }
  }
  return _result;
}
