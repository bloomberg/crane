#include "mem_safety_probe2.h"

MemSafetyProbe2::mylist<uint64_t> MemSafetyProbe2::map_apply(
    const MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>> &fs,
    uint64_t x) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe2::mylist<uint64_t>> _root{};
  std::shared_ptr<MemSafetyProbe2::mylist<uint64_t>> *_write = nullptr;
  const MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>> *cur_fs = &fs;
  while (true) {
    if (std::holds_alternative<
            MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
            cur_fs->v())) {
      auto _value = mylist<uint64_t>::mynil();
      (_write ? *(*_write = std::make_shared<MemSafetyProbe2::mylist<uint64_t>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[f, rest] = std::get<
          MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
          cur_fs->v());
      auto _cell = MemSafetyProbe2::mylist<uint64_t>::Mycons(f(x), nullptr);
      MemSafetyProbe2::mylist<uint64_t> &_node = _write
          ? *(*_write = std::make_shared<MemSafetyProbe2::mylist<uint64_t>>(
                  std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write =
          &std::get<MemSafetyProbe2::mylist<uint64_t>::Mycons>(_node.v_mut()).a1;
      cur_fs = rest.get();
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t MemSafetyProbe2::mysum(const MemSafetyProbe2::mylist<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of mysum.
  struct _call {
    const MemSafetyProbe2::mylist<uint64_t> *l;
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
      const MemSafetyProbe2::mylist<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<MemSafetyProbe2::mylist<uint64_t>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[x, rest] =
            std::get<MemSafetyProbe2::mylist<uint64_t>::Mycons>(l.v());
        _stack.emplace_back(_after_mysum{x});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_mysum>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

MemSafetyProbe2::tree MemSafetyProbe2::fold_tree_build(
    const MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>> &fs,
    uint64_t acc) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe2::tree> _root{};
  std::shared_ptr<MemSafetyProbe2::tree> *_write = nullptr;
  const MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>> *cur_fs = &fs;
  while (true) {
    if (std::holds_alternative<
            MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
            cur_fs->v())) {
      auto _value = tree::leaf();
      (_write ? *(*_write = std::make_shared<MemSafetyProbe2::tree>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[f, rest] = std::get<
          MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
          cur_fs->v());
      auto _cell = MemSafetyProbe2::tree::Node(
          nullptr, f(acc),
          std::make_shared<MemSafetyProbe2::tree>(tree::leaf()));
      MemSafetyProbe2::tree &_node =
          _write ? *(*_write = std::make_shared<MemSafetyProbe2::tree>(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<MemSafetyProbe2::tree::Node>(_node.v_mut()).a0;
      acc = f(acc);
      cur_fs = rest.get();
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t MemSafetyProbe2::apply_all(
    const MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>> &fs,
    uint64_t x) {
  // Explicit stack for the non-tail recursion of apply_all.
  struct _call {
    const MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>> *fs;
  };

  struct _after_apply_all {
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_apply_all>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&fs});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [fs_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>> &fs =
          *fs_ptr;
      if (std::holds_alternative<
              MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
              fs.v())) {
        _result = 0;
      } else {
        const auto &[f, rest] = std::get<
            MemSafetyProbe2::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            fs.v());
        _stack.emplace_back(_after_apply_all{f});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_apply_all>(_popped));
      _stack.pop_back();
      _result = f(x) + _result;
    }
  }
  return _result;
}
