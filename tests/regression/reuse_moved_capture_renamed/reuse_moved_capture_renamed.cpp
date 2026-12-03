#include "reuse_moved_capture_renamed.h"

ReuseMovedCaptureRenamed::mylist<crane::fn<uint64_t(uint64_t)>>
ReuseMovedCaptureRenamed::adders(
    ReuseMovedCaptureRenamed::mylist<ReuseMovedCaptureRenamed::tree> ts) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<ReuseMovedCaptureRenamed::mylist<crane::fn<uint64_t(uint64_t)>>> _root{};
  crane::rc<ReuseMovedCaptureRenamed::mylist<crane::fn<uint64_t(uint64_t)>>> *_write =
      nullptr;
  const ReuseMovedCaptureRenamed::mylist<ReuseMovedCaptureRenamed::tree> *cur_ts =
      &ts;
  while (const auto *m = std::get_if<ReuseMovedCaptureRenamed::mylist<
             ReuseMovedCaptureRenamed::tree>::Mycons>(&cur_ts->v())) {
    const auto &[t, rest] = *m;
    auto _cell =
        ReuseMovedCaptureRenamed::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
            [=, t = std::move(t)](uint64_t _x0) -> uint64_t {
              return t.peek(_x0);
            },
            nullptr);
    ReuseMovedCaptureRenamed::mylist<crane::fn<uint64_t(uint64_t)>> &_node =
        _write ? *(*_write = crane::make_rc<ReuseMovedCaptureRenamed::mylist<
                       crane::fn<uint64_t(uint64_t)>>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<ReuseMovedCaptureRenamed::mylist<
            crane::fn<uint64_t(uint64_t)>>::Mycons>(_node.v_mut()).a1;
    cur_ts = rest.get();
  }
  auto _value = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
  (_write ? *(*_write = crane::make_rc<ReuseMovedCaptureRenamed::mylist<
                  crane::fn<uint64_t(uint64_t)>>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t ReuseMovedCaptureRenamed::apply_all(
    const ReuseMovedCaptureRenamed::mylist<crane::fn<uint64_t(uint64_t)>> &fs,
    uint64_t x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const ReuseMovedCaptureRenamed::mylist<crane::fn<uint64_t(uint64_t)>> *fs;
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
      const ReuseMovedCaptureRenamed::mylist<crane::fn<uint64_t(uint64_t)>> &fs =
          *std::get<_call>(_popped).fs;
      _stack.pop_back();
      if (std::holds_alternative<ReuseMovedCaptureRenamed::mylist<
              crane::fn<uint64_t(uint64_t)>>::Mynil>(fs.v())) {
        _result = 0;
      } else {
        const auto &[f, rest] = std::get<ReuseMovedCaptureRenamed::mylist<
            crane::fn<uint64_t(uint64_t)>>::Mycons>(fs.v());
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
