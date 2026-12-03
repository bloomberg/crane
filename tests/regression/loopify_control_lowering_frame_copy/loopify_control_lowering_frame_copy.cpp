#include "loopify_control_lowering_frame_copy.h"

std::pair<LoopifyControlLoweringFrameCopy::tree, bool>
LoopifyControlLoweringFrameCopy::g3(const List<List<bool>> &l38, uint64_t _x,
                                    uint64_t _x0) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t _x0;
    uint64_t _x;
    const List<List<bool>> *l38;
  };

  struct _call_go59 {
    std::pair<LoopifyControlLoweringFrameCopy::tree, bool> _x2;
    List<List<LoopifyControlLoweringFrameCopy::pt>> l60;
    std::shared_ptr<List<List<bool>>> r40;
  };

  struct _after_first_g3 {
    std::shared_ptr<List<List<bool>>> r40;
  };

  struct _after_first_g3_in_Cons {
    std::shared_ptr<List<List<bool>>> r40;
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
      const List<List<bool>> &l38 = *std::get<_call>(_popped).l38;
      auto [_x0, _x, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<List<bool>>::Nil>(l38.v())) {
        _result = std::make_pair(tree::leaf(), true);
      } else {
        const auto &[_, r40] = std::get<List<List<bool>>::Cons>(l38.v());
        _stack.emplace_back(_after_first_g3{r40});
        _stack.emplace_back(_call{
            UINT64_C(0),
            [&]() {
              auto go84 =
                  [&](const List<LoopifyControlLoweringFrameCopy::pt> &l85,
                      uint64_t) -> uint64_t {
                    const List<LoopifyControlLoweringFrameCopy::pt> *cur_l85 =
                        &l85;
                    while (const auto *c = std::get_if<
                               List<LoopifyControlLoweringFrameCopy::pt>::Cons>(
                               &cur_l85->v())) {
                      const auto &[_, rest88] = *c;
                      cur_l85 = rest88.get();
                    }
                    return 0;
                  };
              return go84(List<LoopifyControlLoweringFrameCopy::pt>::nil(),
                          UINT64_C(0));
            }(),
            r40.get()});
      }
    } else if (std::holds_alternative<_call_go59>(_popped)) {
      auto [_x2, l60, r40] = std::move(std::get<_call_go59>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<
              List<List<LoopifyControlLoweringFrameCopy::pt>>::Nil>(l60.v())) {
        _result = std::make_pair(tree::leaf(), true);
      } else {
        const auto &[_, rest63] =
            std::get<List<List<LoopifyControlLoweringFrameCopy::pt>>::Cons>(
                l60.v());
        _stack.emplace_back(_after_first_g3_in_Cons{r40, rest63});
        _stack.emplace_back(_call{UINT64_C(0), UINT64_C(0), crane_raw(r40)});
      }
    } else if (std::holds_alternative<_after_first_g3>(_popped)) {
      auto [r40] = std::move(std::get<_after_first_g3>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _call_go59{std::move(_result),
                     List<List<LoopifyControlLoweringFrameCopy::pt>>::nil(),
                     std::move(r40)});
    } else {
      auto [r40, rest63] =
          std::move(std::get<_after_first_g3_in_Cons>(_popped));
      _stack.pop_back();
      _stack.emplace_back(
          _call_go59{std::move(_result), *rest63, std::move(r40)});
    }
  }
  return _result;
}

LoopifyControlLoweringFrameCopy::ptree<int64_t>
LoopifyControlLoweringFrameCopy::g1(
    const LoopifyControlLoweringFrameCopy::tree &t,
    std::pair<bool, std::pair<bool, uint64_t>> _x,
    std::pair<uint64_t, uint64_t> _x0) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    std::pair<uint64_t, uint64_t> _x0;
    std::pair<bool, std::pair<bool, uint64_t>> _x;
    const LoopifyControlLoweringFrameCopy::tree *t;
  };

  struct _call_go {
    LoopifyControlLoweringFrameCopy::ptree<int64_t> _x3;
    List<std::pair<uint64_t, uint64_t>> l;
    std::shared_ptr<LoopifyControlLoweringFrameCopy::tree> tl;
  };

  struct _after_first_g1 {
    std::shared_ptr<LoopifyControlLoweringFrameCopy::tree> tl;
    std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> r;
  };

  using _frame = std::variant<_call, _call_go, _after_first_g1>;
  LoopifyControlLoweringFrameCopy::ptree<int64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{_x0, _x, &t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyControlLoweringFrameCopy::tree &t =
          *std::get<_call>(_popped).t;
      auto [_x0, _x, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyControlLoweringFrameCopy::tree::Leaf>(
              t.v())) {
        _result = ptree<int64_t>::pleaf();
      } else {
        const auto &[tl, _, _] =
            std::get<LoopifyControlLoweringFrameCopy::tree::Node>(t.v());
        _stack.emplace_back(
            _call_go{ptree<int64_t>::pleaf(),
                     List<std::pair<uint64_t, uint64_t>>::nil(), tl});
      }
    } else if (std::holds_alternative<_call_go>(_popped)) {
      auto [_x3, l, tl] = std::move(std::get<_call_go>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<std::pair<uint64_t, uint64_t>>::Nil>(
              l.v())) {
        _result = ptree<int64_t>::pleaf();
      } else {
        const auto &[_, r] =
            std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(l.v());
        _stack.emplace_back(_after_first_g1{tl, r});
        _stack.emplace_back(
            _call{std::make_pair(UINT64_C(0), UINT64_C(0)),
                  std::make_pair(true, std::make_pair(true, UINT64_C(0))),
                  crane_raw(tl)});
      }
    } else {
      auto [tl, r] = std::move(std::get<_after_first_g1>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_go{std::move(_result), *r, std::move(tl)});
    }
  }
  return _result;
}
