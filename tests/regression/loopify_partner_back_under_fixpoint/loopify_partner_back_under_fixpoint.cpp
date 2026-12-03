#include "loopify_partner_back_under_fixpoint.h"

uint64_t LoopifyPartnerBackUnderFixpoint::tree_size(
    const LoopifyPartnerBackUnderFixpoint::tree &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyPartnerBackUnderFixpoint::tree *t;
  };

  struct _call_sizes {
    const List<LoopifyPartnerBackUnderFixpoint::tree> *l;
  };

  struct _after_sizes {
    uint64_t n;
  };

  struct _after_first_tree_size {
    const List<LoopifyPartnerBackUnderFixpoint::tree> *rest;
  };

  struct _after_second_sizes {
    uint64_t tree_size_t0;
  };

  using _frame = std::variant<_call, _call_sizes, _after_sizes,
                              _after_first_tree_size, _after_second_sizes>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyPartnerBackUnderFixpoint::tree &t =
          *std::get<_call>(_popped).t;
      _stack.pop_back();
      const auto &[n, kids] =
          std::get<LoopifyPartnerBackUnderFixpoint::tree::Node>(t.v());
      const auto &[ts] =
          std::get<LoopifyPartnerBackUnderFixpoint::forest::Forest0>(kids->v());
      _stack.emplace_back(_after_sizes{n});
      _stack.emplace_back(_call_sizes{ts.get()});
    } else if (std::holds_alternative<_call_sizes>(_popped)) {
      const List<LoopifyPartnerBackUnderFixpoint::tree> &l =
          *std::get<_call_sizes>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<
              List<LoopifyPartnerBackUnderFixpoint::tree>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[t0, rest] =
            std::get<List<LoopifyPartnerBackUnderFixpoint::tree>::Cons>(l.v());
        _stack.emplace_back(_after_first_tree_size{rest.get()});
        _stack.emplace_back(_call{&t0});
      }
    } else if (std::holds_alternative<_after_sizes>(_popped)) {
      auto [n] = std::move(std::get<_after_sizes>(_popped));
      _stack.pop_back();
      _result = n + _result;
    } else if (std::holds_alternative<_after_first_tree_size>(_popped)) {
      const List<LoopifyPartnerBackUnderFixpoint::tree> &rest =
          *std::get<_after_first_tree_size>(_popped).rest;
      _stack.pop_back();
      _stack.emplace_back(_after_second_sizes{_result});
      _stack.emplace_back(_call_sizes{&rest});
    } else {
      auto [tree_size_t0] = std::move(std::get<_after_second_sizes>(_popped));
      _stack.pop_back();
      _result = tree_size_t0 + _result;
    }
  }
  return _result;
}

uint64_t LoopifyPartnerBackUnderFixpoint::forest_size(
    const LoopifyPartnerBackUnderFixpoint::forest &f) {
  const auto &[ts] =
      std::get<LoopifyPartnerBackUnderFixpoint::forest::Forest0>(f.v());
  const List<LoopifyPartnerBackUnderFixpoint::tree> &l = *ts;

  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<LoopifyPartnerBackUnderFixpoint::tree> *l;
  };

  struct _after_sizes {
    uint64_t _tmp2;
  };

  using _frame = std::variant<_call, _after_sizes>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<LoopifyPartnerBackUnderFixpoint::tree> &l =
          *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<
              List<LoopifyPartnerBackUnderFixpoint::tree>::Nil>(l.v())) {
        _result = 0;
      } else {
        const auto &[t, rest] =
            std::get<List<LoopifyPartnerBackUnderFixpoint::tree>::Cons>(l.v());
        _stack.emplace_back(_after_sizes{tree_size(t)});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [_tmp2_saved] = std::move(std::get<_after_sizes>(_popped));
      _stack.pop_back();
      _result = _tmp2_saved + _result;
    }
  }
  return _result;
}

LoopifyPartnerBackUnderFixpoint::tree LoopifyPartnerBackUnderFixpoint::chain(
    uint64_t k, LoopifyPartnerBackUnderFixpoint::tree t) {
  LoopifyPartnerBackUnderFixpoint::tree cur_t = std::move(t);
  while (k != 0) {
    cur_t = tree::node(
        1,
        forest::forest0(List<LoopifyPartnerBackUnderFixpoint::tree>::cons(
            std::move(cur_t),
            List<LoopifyPartnerBackUnderFixpoint::tree>::cons(
                tree::node(
                    1, forest::forest0(
                           List<LoopifyPartnerBackUnderFixpoint::tree>::nil())),
                List<LoopifyPartnerBackUnderFixpoint::tree>::nil()))));
    --k;
  }
  return cur_t;
}
