#include "mutual_st_frame_plan_binder.h"

MutualStFramePlanBinder::st<MutualStFramePlanBinder::ptree<uint64_t>>
MutualStFramePlanBinder::h4a(const List<MutualStFramePlanBinder::tree> &n50) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<MutualStFramePlanBinder::tree> *n50;
  };

  struct _call_go65 {
    MutualStFramePlanBinder::st<MutualStFramePlanBinder::ptree<uint64_t>> _x0;
    List<std::pair<bool, MutualStFramePlanBinder::tree>> l66;
    std::shared_ptr<List<MutualStFramePlanBinder::tree>> r64;
  };

  struct _after_first_h4a {
    std::shared_ptr<List<MutualStFramePlanBinder::tree>> r64;
  };

  using _frame = std::variant<_call, _call_go65, _after_first_h4a>;
  MutualStFramePlanBinder::st<MutualStFramePlanBinder::ptree<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&n50});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<MutualStFramePlanBinder::tree> &n50 =
          *std::get<_call>(_popped).n50;
      _stack.pop_back();
      if (std::holds_alternative<List<MutualStFramePlanBinder::tree>::Nil>(
              n50.v())) {
        _result = sret<MutualStFramePlanBinder::ptree<uint64_t>>(
            ptree<uint64_t>::pleaf());
      } else {
        const auto &[_, r64] =
            std::get<List<MutualStFramePlanBinder::tree>::Cons>(n50.v());
        _stack.emplace_back(_after_first_h4a{r64});
        _stack.emplace_back(_call{r64.get()});
      }
    } else if (std::holds_alternative<_call_go65>(_popped)) {
      auto [_x0, l66, r64] = std::move(std::get<_call_go65>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<
              List<std::pair<bool, MutualStFramePlanBinder::tree>>::Nil>(
              l66.v())) {
        _stack.emplace_back(_call{crane_raw(r64)});
      } else {
        const auto &[_, rest69] =
            std::get<List<std::pair<bool,
                                    MutualStFramePlanBinder::tree>>::Cons>(
                l66.v());
        _stack.emplace_back(_call_go65{
            sret<MutualStFramePlanBinder::ptree<uint64_t>>(
                ptree<uint64_t>::pleaf()),
            *rest69, std::move(r64)});
      }
    } else {
      auto [r64] = std::move(std::get<_after_first_h4a>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_go65{
          std::move(_result),
          List<std::pair<bool, MutualStFramePlanBinder::tree>>::nil(),
          std::move(r64)});
    }
  }
  return _result;
}

uint64_t
MutualStFramePlanBinder::h4b(const List<MutualStFramePlanBinder::tree> &n76) {
  if (std::holds_alternative<List<MutualStFramePlanBinder::tree>::Nil>(n76.v())) {
    return 9;
  }
  return mconcat<MutualStFramePlanBinder::mon_nat, uint64_t>(
      List<uint64_t>::of({252, 8, 42, 5}));
}
