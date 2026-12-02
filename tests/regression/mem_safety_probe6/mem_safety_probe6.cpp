#include "mem_safety_probe6.h"

MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe6::build_chain(const MemSafetyProbe6::mylist<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>>> _root{};
  std::shared_ptr<MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>>> *_write =
      nullptr;
  const MemSafetyProbe6::mylist<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe6::mylist<uint64_t>::Mynil>(
            cur_l->v())) {
      auto _value = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
      (_write ? *(*_write = std::make_shared<
                      MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] =
          std::get<MemSafetyProbe6::mylist<uint64_t>::Mycons>(cur_l->v());
      const MemSafetyProbe6::mylist<uint64_t> &xs_value = *xs;
      uint64_t rest_len = xs_value.length();
      auto _cell =
          MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
              [=](uint64_t n) { return x + rest_len + n; },
              nullptr);
      MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>> &_node = _write
          ? *(*_write = std::make_shared<
                  MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>>>(
                  std::move(_cell)))
          : _root.emplace(std::move(_cell));
      _write =
          &std::get<
              MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
              _node.v_mut())
              .a1;
      cur_l = &xs_value;
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t MemSafetyProbe6::apply_chain(
    const MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>> &fns,
    uint64_t x) {
  // Explicit stack for the non-tail recursion of apply_chain.
  struct _call {
    const MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>> *fns;
  };

  struct _after_apply_chain {
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_apply_chain>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&fns});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [fns_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>> &fns =
          *fns_ptr;
      if (std::holds_alternative<
              MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
              fns.v())) {
        _result = x;
      } else {
        const auto &[f, rest] = std::get<
            MemSafetyProbe6::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            fns.v());
        _stack.emplace_back(_after_apply_chain{f});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_apply_chain>(_popped));
      _stack.pop_back();
      _result = f(_result);
    }
  }
  return _result;
}

uint64_t
MemSafetyProbe6::capture_and_reuse(uint64_t,
                                   const MemSafetyProbe6::mylist<uint64_t> &l) {
  if (std::holds_alternative<MemSafetyProbe6::mylist<uint64_t>::Mynil>(l.v())) {
    return 0;
  } else {
    const auto &[x, xs] =
        std::get<MemSafetyProbe6::mylist<uint64_t>::Mycons>(l.v());
    const MemSafetyProbe6::mylist<uint64_t> &xs_value = *xs;
    crane::fn<uint64_t(uint64_t)> f =
        [=, xs_value = xs_value](uint64_t n) { return xs_value.length() + n; };
    uint64_t tail_len = xs_value.length();
    return f(x) + tail_len;
  }
}
