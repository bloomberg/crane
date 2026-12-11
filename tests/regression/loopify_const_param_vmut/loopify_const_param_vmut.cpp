#include "loopify_const_param_vmut.h"

List<std::string>
LoopifyConstParamVmut::refs(const LoopifyConstParamVmut::expr &e) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyConstParamVmut::expr *e;
  };

  struct _call_all {
    const List<LoopifyConstParamVmut::expr> *xs;
  };

  struct _after_first_refs {
    const List<LoopifyConstParamVmut::expr> *ys;
  };

  struct _after_second_all {
    List<std::string> refs_a;
  };

  struct _after_first_refs_in_Cons {
    const List<LoopifyConstParamVmut::expr> *tl;
  };

  struct _after_second_all_in_Cons {
    List<std::string> refs_x;
  };

  using _frame =
      std::variant<_call, _call_all, _after_first_refs, _after_second_all,
                   _after_first_refs_in_Cons, _after_second_all_in_Cons>;
  List<std::string> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&e});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyConstParamVmut::expr &e = *std::get<_call>(_popped).e;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyConstParamVmut::expr::Col>(e.v())) {
        const auto &[r] = std::get<LoopifyConstParamVmut::expr::Col>(e.v());
        _result = List<std::string>::cons(r, List<std::string>::nil());
      } else if (
              std::holds_alternative<LoopifyConstParamVmut::expr::Lit>(e.v())) {
        _result = List<std::string>::nil();
      } else if (std::holds_alternative<LoopifyConstParamVmut::expr::Fn>(e.v())) {
        const auto &[_, xs] = std::get<LoopifyConstParamVmut::expr::Fn>(e.v());
        _stack.emplace_back(_call_all{xs.get()});
      } else {
        const auto &[a, ys] = std::get<LoopifyConstParamVmut::expr::Inn>(e.v());
        _stack.emplace_back(_after_first_refs{ys.get()});
        _stack.emplace_back(_call{a.get()});
      }
    } else if (std::holds_alternative<_call_all>(_popped)) {
      const List<LoopifyConstParamVmut::expr> &xs =
          *std::get<_call_all>(_popped).xs;
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyConstParamVmut::expr>::Nil>(xs.v())) {
        _result = List<std::string>::nil();
      } else {
        const auto &[x, tl] =
            std::get<List<LoopifyConstParamVmut::expr>::Cons>(xs.v());
        _stack.emplace_back(_after_first_refs_in_Cons{tl.get()});
        _stack.emplace_back(_call{&x});
      }
    } else if (std::holds_alternative<_after_first_refs>(_popped)) {
      const List<LoopifyConstParamVmut::expr> &ys =
          *std::get<_after_first_refs>(_popped).ys;
      _stack.pop_back();
      _stack.emplace_back(_after_second_all{std::move(_result)});
      _stack.emplace_back(_call_all{&ys});
    } else if (std::holds_alternative<_after_second_all>(_popped)) {
      auto [refs_a] = std::move(std::get<_after_second_all>(_popped));
      _stack.pop_back();
      _result = refs_a.app(std::move(_result));
    } else if (std::holds_alternative<_after_first_refs_in_Cons>(_popped)) {
      const List<LoopifyConstParamVmut::expr> &tl =
          *std::get<_after_first_refs_in_Cons>(_popped).tl;
      _stack.pop_back();
      _stack.emplace_back(_after_second_all_in_Cons{std::move(_result)});
      _stack.emplace_back(_call_all{&tl});
    } else {
      auto [refs_x] = std::move(std::get<_after_second_all_in_Cons>(_popped));
      _stack.pop_back();
      _result = refs_x.app(std::move(_result));
    }
  }
  return _result;
}
