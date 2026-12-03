#include "nontail_fold_resume_plan.h"

List<NontailFoldResumePlan::pt> NontailFoldResumePlan::g4(uint64_t n80,
                                                          int64_t x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    int64_t x;
    uint64_t n80;
  };

  struct _call_go92 {
    int64_t x0;
    crane::fn<List<NontailFoldResumePlan::pt>(int64_t)> acc94;
    List<NontailFoldResumePlan::pt> l93;
    uint64_t m81;
  };

  using _frame = std::variant<_call, _call_go92>;
  List<NontailFoldResumePlan::pt> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{x, n80});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [x, n80] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (n80 == 0) {
        _result = List<NontailFoldResumePlan::pt>::nil();
      } else {
        uint64_t m81 = n80 - 1;
        _stack.emplace_back(_call_go92{
            x,
            [](int64_t) { return List<NontailFoldResumePlan::pt>::nil(); },
            List<NontailFoldResumePlan::pt>::nil(),
            m81});
      }
    } else {
      auto [x0, acc94, l93, m81] = std::move(std::get<_call_go92>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<NontailFoldResumePlan::pt>::Nil>(l93.v())) {
        _stack.emplace_back(_call{x0, m81});
      } else {
        const auto &[_, rest96] =
            std::get<List<NontailFoldResumePlan::pt>::Cons>(l93.v());
        _stack.emplace_back(_call_go92{x0, std::move(acc94), *rest96, m81});
      }
    }
  }
  return _result;
}
