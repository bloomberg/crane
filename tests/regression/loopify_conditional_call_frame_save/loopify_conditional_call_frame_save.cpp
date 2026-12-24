#include "loopify_conditional_call_frame_save.h"

List<LoopifyConditionalCallFrameSave::d>
LoopifyConditionalCallFrameSave::f(const LoopifyConditionalCallFrameSave::d &t0,
                                   uint64_t n) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyConditionalCallFrameSave::d *t0;
  };

  struct _after_first_f {
    const LoopifyConditionalCallFrameSave::d *x;
    std::shared_ptr<List<LoopifyConditionalCallFrameSave::d>> y;
  };

  struct _after_second_f {
    std::shared_ptr<List<LoopifyConditionalCallFrameSave::d>> y;
    List<LoopifyConditionalCallFrameSave::d> _tmp3;
  };

  struct _after_f {
    std::shared_ptr<List<LoopifyConditionalCallFrameSave::d>> y;
    List<LoopifyConditionalCallFrameSave::d> _tmp3;
  };

  using _frame = std::variant<_call, _after_first_f, _after_second_f, _after_f>;
  List<LoopifyConditionalCallFrameSave::d> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t0});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyConditionalCallFrameSave::d &t0 =
          *std::get<_call>(_popped).t0;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyConditionalCallFrameSave::d::K>(t0.v())) {
        _result = List<LoopifyConditionalCallFrameSave::d>::nil();
      } else {
        const auto &[x, z, y] =
            std::get<LoopifyConditionalCallFrameSave::d::L>(t0.v());
        List<LoopifyConditionalCallFrameSave::d> _tmp3;
        if (Nat::even(n)) {
          _stack.emplace_back(_after_first_f{x.get(), y});
          _stack.emplace_back(_call{z.get()});
        } else {
          _tmp3 = List<LoopifyConditionalCallFrameSave::d>::nil();
          _stack.emplace_back(_after_f{y, std::move(_tmp3)});
          _stack.emplace_back(_call{x.get()});
        }
      }
    } else if (std::holds_alternative<_after_first_f>(_popped)) {
      const LoopifyConditionalCallFrameSave::d &x =
          *std::get<_after_first_f>(_popped).x;
      auto [_, y] = std::move(std::get<_after_first_f>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_f{y, _result.app(*y)});
      _stack.emplace_back(_call{&x});
    } else if (std::holds_alternative<_after_second_f>(_popped)) {
      auto [y, _tmp3_saved] = std::move(std::get<_after_second_f>(_popped));
      _stack.pop_back();
      _result = _tmp3_saved.app(_result.app(*y));
    } else {
      auto [y, _tmp3_saved] = std::move(std::get<_after_f>(_popped));
      _stack.pop_back();
      _result = _tmp3_saved.app(_result.app(*y));
    }
  }
  return _result;
}

bool Nat::even(uint64_t n) {
  while (n != 0) {
    uint64_t n0 = n - 1;
    if (n0 == 0) {
      return false;
    }
    uint64_t n_ = n0 - 1;
    n = n_;
  }
  return true;
}
