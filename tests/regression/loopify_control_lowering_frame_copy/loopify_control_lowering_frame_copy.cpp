#include "loopify_control_lowering_frame_copy.h"

std::pair<LoopifyControlLoweringFrameCopy::tree, bool>
LoopifyControlLoweringFrameCopy::g3(const List<List<bool>> &l38, uint64_t _x,
                                    uint64_t _x0) {
  // Explicit stack for the non-tail recursion of g3.
  struct _call {
    uint64_t _x0;
    uint64_t _x;
    const List<List<bool>> *l38;
  };

  struct _call_go59 {
    std::pair<LoopifyControlLoweringFrameCopy::tree, bool> _x2;
    List<List<LoopifyControlLoweringFrameCopy::pt>> l60;
    const List<List<bool>> *r40_value;
  };

  struct _after_first_g3 {
    std::shared_ptr<List<List<bool>>> r40;
  };

  struct _after_first_g3_in_Cons {
    const List<List<bool>> *r40_value;
    std::shared_ptr<List<List<LoopifyControlLoweringFrameCopy::pt>>> rest63;
  };

  using _frame =
      std::variant<_call, _call_go59, _after_first_g3, _after_first_g3_in_Cons>;
  std::pair<LoopifyControlLoweringFrameCopy::tree, bool> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{_x0, _x, &l38});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [_x0, _x, l38_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<List<bool>> &l38 = *l38_ptr;
      if (std::holds_alternative<List<List<bool>>::Nil>(l38.v())) {
        _result = std::make_pair(tree::leaf(), true);
      } else {
        const auto &[_, r40] = std::get<List<List<bool>>::Cons>(l38.v());
        const List<List<bool>> &r40_value = *r40;
        _stack.emplace_back(_after_first_g3{r40});
        _stack.emplace_back(_call{
            UINT64_C(0),
            []() {
              auto go84 =
                  [](const List<LoopifyControlLoweringFrameCopy::pt> &l85,
                     uint64_t) -> uint64_t {
                    // Tail recursion as a loop.
                    const List<LoopifyControlLoweringFrameCopy::pt> *cur_l85 =
                        &l85;
                    while (true) {
                      if (std::holds_alternative<
                              List<LoopifyControlLoweringFrameCopy::pt>::Nil>(
                              cur_l85->v())) {
                        return 0;
                      } else {
                        const auto &[_, rest88] = std::get<
                            List<LoopifyControlLoweringFrameCopy::pt>::Cons>(
                            cur_l85->v());
                        cur_l85 = rest88.get();
                      }
                    }
                  };
              return go84(
                  List<uint64_t>::cons(UINT64_C(0),
                                       List<uint64_t>::nil())
                      .template fold_right<
                      List<LoopifyControlLoweringFrameCopy::pt>>(
                      [](uint64_t, List<LoopifyControlLoweringFrameCopy::pt>) {
                        return List<LoopifyControlLoweringFrameCopy::pt>::nil();
                      },
                      List<LoopifyControlLoweringFrameCopy::pt>::nil()),
                  UINT64_C(0));
            }(),
            r40.get()});
      }
    } else if (std::holds_alternative<_call_go59>(_popped)) {
      auto [_x2, l60, r40_value_ptr] = std::move(std::get<_call_go59>(_popped));
      _stack.pop_back();
      const List<List<bool>> &r40_value = *r40_value_ptr;
      if (std::holds_alternative<
              List<List<LoopifyControlLoweringFrameCopy::pt>>::Nil>(l60.v())) {
        _result = std::make_pair(tree::leaf(), true);
      } else {
        const auto &[_, rest63] =
            std::get<List<List<LoopifyControlLoweringFrameCopy::pt>>::Cons>(
                l60.v());
        _stack.emplace_back(_after_first_g3_in_Cons{&r40_value, rest63});
        _stack.emplace_back(_call{UINT64_C(0), UINT64_C(0), &r40_value});
      }
    } else if (std::holds_alternative<_after_first_g3>(_popped)) {
      auto [r40] = std::move(std::get<_after_first_g3>(_popped));
      _stack.pop_back();
      const List<List<bool>> &r40_value = *r40;
      _stack.emplace_back(
          _call_go59{std::move(_result),
                     List<List<LoopifyControlLoweringFrameCopy::pt>>::nil(),
                     crane_raw(r40)});
    } else {
      auto [r40_value_ptr, rest63] =
          std::move(std::get<_after_first_g3_in_Cons>(_popped));
      _stack.pop_back();
      const List<List<bool>> &r40_value = *r40_value_ptr;
      _stack.emplace_back(_call_go59{std::move(_result), *rest63, &r40_value});
    }
  }
  return _result;
}

LoopifyControlLoweringFrameCopy::ptree<int64_t>
LoopifyControlLoweringFrameCopy::g1(
    const LoopifyControlLoweringFrameCopy::tree &t,
    std::pair<bool, std::pair<bool, uint64_t>> _x,
    std::pair<uint64_t, uint64_t> _x0) {
  // Explicit stack for the non-tail recursion of g1.
  struct _call {
    std::pair<uint64_t, uint64_t> _x0;
    std::pair<bool, std::pair<bool, uint64_t>> _x;
    const LoopifyControlLoweringFrameCopy::tree *t;
  };

  struct _call_go {
    LoopifyControlLoweringFrameCopy::ptree<int64_t> _x3;
    List<std::pair<uint64_t, uint64_t>> l;
    const LoopifyControlLoweringFrameCopy::tree *tl_value;
  };

  struct _after_first_g1 {
    const LoopifyControlLoweringFrameCopy::tree *tl_value;
    std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> r;
  };

  using _frame = std::variant<_call, _call_go, _after_first_g1>;
  LoopifyControlLoweringFrameCopy::ptree<int64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{_x0, _x, &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [_x0, _x, t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyControlLoweringFrameCopy::tree &t = *t_ptr;
      if (std::holds_alternative<LoopifyControlLoweringFrameCopy::tree::Leaf>(
              t.v())) {
        _result = ptree<int64_t>::pleaf();
      } else {
        const auto &[tl, _, _] =
            std::get<LoopifyControlLoweringFrameCopy::tree::Node>(t.v());
        const LoopifyControlLoweringFrameCopy::tree &tl_value = *tl;
        _stack.emplace_back(_call_go{
            ptree<int64_t>::pleaf(),
            List<String>::nil().template flat_map<std::pair<uint64_t,
                                                            uint64_t>>([](
                String) { return List<std::pair<uint64_t, uint64_t>>::nil(); }),
            tl.get()});
      }
    } else if (std::holds_alternative<_call_go>(_popped)) {
      auto [_x3, l, tl_value_ptr] = std::move(std::get<_call_go>(_popped));
      _stack.pop_back();
      const LoopifyControlLoweringFrameCopy::tree &tl_value = *tl_value_ptr;
      if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
              l.v())) {
        _result = ptree<int64_t>::pleaf();
      } else {
        const auto &[_, r] =
            std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(l.v());
        _stack.emplace_back(_after_first_g1{&tl_value, r});
        _stack.emplace_back(_call{
            std::make_pair(UINT64_C(0), UINT64_C(0)),
            std::make_pair(true, std::make_pair(true, UINT64_C(0))),
            &tl_value});
      }
    } else {
      auto [tl_value_ptr, r] = std::move(std::get<_after_first_g1>(_popped));
      _stack.pop_back();
      const LoopifyControlLoweringFrameCopy::tree &tl_value = *tl_value_ptr;
      _stack.emplace_back(_call_go{std::move(_result), *r, &tl_value});
    }
  }
  return _result;
}
