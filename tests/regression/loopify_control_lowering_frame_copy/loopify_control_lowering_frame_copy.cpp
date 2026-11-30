#include "loopify_control_lowering_frame_copy.h"

std::pair<LoopifyControlLoweringFrameCopy::tree, bool>
LoopifyControlLoweringFrameCopy::g3(const List<List<bool>> &l38, uint64_t _x,
                                    uint64_t _x0) {
  // Explicit stack replaces the non-tail recursion of g3: _call frames are
  // pending calls, _after frames resume a caller.
  struct _call {
    uint64_t _x0;
    uint64_t _x;
    const List<List<bool>> *l38;
  };

  struct _call_go59 {
    std::pair<LoopifyControlLoweringFrameCopy::tree, bool> _x2;
    List<List<LoopifyControlLoweringFrameCopy::pt>> l60;
    const List<List<bool>> *a1_value;
  };

  struct _after_g3_in_Cons {
    std::shared_ptr<List<List<bool>>> a1;
  };

  struct _after_g3_in_Cons_2 {
    const List<List<bool>> *a1_value;
    std::shared_ptr<List<List<LoopifyControlLoweringFrameCopy::pt>>> a10;
  };

  using _frame =
      std::variant<_call, _call_go59, _after_g3_in_Cons, _after_g3_in_Cons_2>;
  std::pair<LoopifyControlLoweringFrameCopy::tree, bool> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{_x0, _x, &l38});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto _f = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      uint64_t _x0 = _f._x0;
      uint64_t _x = _f._x;
      const List<List<bool>> &l38 = *_f.l38;
      if (std::holds_alternative<typename List<List<bool>>::Nil>(l38.v())) {
        _result = std::make_pair(tree::leaf(), true);
      } else {
        const auto &[_, a1] =
            std::get<typename List<List<bool>>::Cons>(l38.v());
        const List<List<bool>> &a1_value = *a1;
        _stack.emplace_back(_after_g3_in_Cons{a1});
        _stack.emplace_back(_call{
            UINT64_C(0),
            []() {
              auto go84 =
                  [](const List<LoopifyControlLoweringFrameCopy::pt> &l85,
                     uint64_t) -> uint64_t {
                    // Loop replaces the tail recursion: each recursive call
                    // updates the loop variables.
                    const List<LoopifyControlLoweringFrameCopy::pt> *_loop_l85 =
                        &l85;
                    while (true) {
                      if (std::holds_alternative<typename List<
                              LoopifyControlLoweringFrameCopy::pt>::Nil>(
                              _loop_l85->v())) {
                        return 0;
                      } else {
                        const auto &[_, a3] = std::get<typename List<
                            LoopifyControlLoweringFrameCopy::pt>::Cons>(
                            _loop_l85->v());
                        _loop_l85 = crane_raw(a3);
                      }
                    }
                  };
              return go84(
                  List<uint64_t>::cons(UINT64_C(0),
                                       List<uint64_t>::nil())
                      .template fold_right<
                      List<LoopifyControlLoweringFrameCopy::pt>>(
                      [](uint64_t,
                         List<LoopifyControlLoweringFrameCopy::pt>) {
                        return List<LoopifyControlLoweringFrameCopy::pt>::nil();
                      },
                      List<LoopifyControlLoweringFrameCopy::pt>::nil()),
                  UINT64_C(0));
            }(),
            crane_raw(a1)});
      }
    } else if (std::holds_alternative<_call_go59>(_popped)) {
      auto _f = std::move(std::get<_call_go59>(_popped));
      _stack.pop_back();
      const std::pair<LoopifyControlLoweringFrameCopy::tree, bool> &_x2 =
          _f._x2;
      const List<List<LoopifyControlLoweringFrameCopy::pt>> &l60 = _f.l60;
      const List<List<bool>> &a1_value = *_f.a1_value;
      if (std::holds_alternative<
              typename List<List<LoopifyControlLoweringFrameCopy::pt>>::Nil>(
              l60.v())) {
        _result = std::make_pair(tree::leaf(), true);
      } else {
        const auto &[_, a10] = std::get<
            typename List<List<LoopifyControlLoweringFrameCopy::pt>>::Cons>(
            l60.v());
        _stack.emplace_back(_after_g3_in_Cons_2{&a1_value, a10});
        _stack.emplace_back(_call{UINT64_C(0), UINT64_C(0), &a1_value});
      }
    } else if (std::holds_alternative<_after_g3_in_Cons>(_popped)) {
      auto _f = std::move(std::get<_after_g3_in_Cons>(_popped));
      _stack.pop_back();
      std::shared_ptr<List<List<bool>>> a1 = std::move(_f.a1);
      const List<List<bool>> &a1_value = *a1;
      _stack.emplace_back(
          _call_go59{std::move(_result),
                     List<List<LoopifyControlLoweringFrameCopy::pt>>::nil(),
                     crane_raw(a1)});
    } else {
      auto _f = std::move(std::get<_after_g3_in_Cons_2>(_popped));
      _stack.pop_back();
      const List<List<bool>> &a1_value = *_f.a1_value;
      std::shared_ptr<List<List<LoopifyControlLoweringFrameCopy::pt>>> a10 =
          std::move(_f.a10);
      _stack.emplace_back(_call_go59{std::move(_result), *a10, &a1_value});
    }
  }
  return _result;
}

LoopifyControlLoweringFrameCopy::ptree<int64_t>
LoopifyControlLoweringFrameCopy::g1(
    const LoopifyControlLoweringFrameCopy::tree &t,
    std::pair<bool, std::pair<bool, uint64_t>> _x,
    std::pair<uint64_t, uint64_t> _x0) {
  // Explicit stack replaces the non-tail recursion of g1: _call frames are
  // pending calls, _after frames resume a caller.
  struct _call {
    std::pair<uint64_t, uint64_t> _x0;
    std::pair<bool, std::pair<bool, uint64_t>> _x;
    const LoopifyControlLoweringFrameCopy::tree *t;
  };

  struct _call_go {
    LoopifyControlLoweringFrameCopy::ptree<int64_t> _x3;
    List<std::pair<uint64_t, uint64_t>> l;
    const LoopifyControlLoweringFrameCopy::tree *a0_value;
  };

  struct _after_g1_in_Cons {
    const LoopifyControlLoweringFrameCopy::tree *a0_value;
    std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> a10;
  };

  using _frame = std::variant<_call, _call_go, _after_g1_in_Cons>;
  LoopifyControlLoweringFrameCopy::ptree<int64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{_x0, _x, &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto _f = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      std::pair<uint64_t, uint64_t> _x0 = _f._x0;
      std::pair<bool, std::pair<bool, uint64_t>> _x = _f._x;
      const LoopifyControlLoweringFrameCopy::tree &t = *_f.t;
      if (std::holds_alternative<
              typename LoopifyControlLoweringFrameCopy::tree::Leaf>(t.v())) {
        _result = ptree<int64_t>::pleaf();
      } else {
        const auto &[a0, _, _] =
            std::get<typename LoopifyControlLoweringFrameCopy::tree::Node>(
                t.v());
        const LoopifyControlLoweringFrameCopy::tree &a0_value = *a0;
        _stack.emplace_back(_call_go{
            ptree<int64_t>::pleaf(),
            List<String>::nil().template flat_map<std::pair<uint64_t,
                                                            uint64_t>>([](
                String) { return List<std::pair<uint64_t, uint64_t>>::nil(); }),
            crane_raw(a0)});
      }
    } else if (std::holds_alternative<_call_go>(_popped)) {
      auto _f = std::move(std::get<_call_go>(_popped));
      _stack.pop_back();
      const LoopifyControlLoweringFrameCopy::ptree<int64_t> &_x3 = _f._x3;
      const List<std::pair<uint64_t, uint64_t>> &l = _f.l;
      const LoopifyControlLoweringFrameCopy::tree &a0_value = *_f.a0_value;
      if (std::holds_alternative<
              typename List<std::pair<uint64_t, uint64_t>>::Nil>(l.v())) {
        _result = ptree<int64_t>::pleaf();
      } else {
        const auto &[_, a10] =
            std::get<typename List<std::pair<uint64_t, uint64_t>>::Cons>(l.v());
        _stack.emplace_back(_after_g1_in_Cons{&a0_value, a10});
        _stack.emplace_back(_call{
            std::make_pair(UINT64_C(0), UINT64_C(0)),
            std::make_pair(true, std::make_pair(true, UINT64_C(0))),
            &a0_value});
      }
    } else {
      auto _f = std::move(std::get<_after_g1_in_Cons>(_popped));
      _stack.pop_back();
      const LoopifyControlLoweringFrameCopy::tree &a0_value = *_f.a0_value;
      std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> a10 =
          std::move(_f.a10);
      _stack.emplace_back(_call_go{std::move(_result), *a10, &a0_value});
    }
  }
  return _result;
}
