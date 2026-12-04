#include "loopify_local_fix_in_frame.h"

bool LoopifyLocalFixInFrame::matches(const List<uint64_t> &p,
                                     const List<uint64_t> &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *t;
    const List<uint64_t> *p;
  };

  struct _call_any {
    const List<uint64_t> *t0;
    std::shared_ptr<List<uint64_t>> rest;
  };

  struct _after_first_matches {
    std::shared_ptr<List<uint64_t>> rest;
    List<uint64_t> t0;
  };

  struct _after_second_any {
    bool matches_result;
  };

  using _frame =
      std::variant<_call, _call_any, _after_first_matches, _after_second_any>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t, &p});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &t = *std::get<_call>(_popped).t;
      const List<uint64_t> &p = *std::get<_call>(_popped).p;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(p.v())) {
        if (std::holds_alternative<List<uint64_t>::Nil>(t.v())) {
          _result = true;
        } else {
          _result = false;
        }
      } else {
        const auto &[_, rest] = std::get<List<uint64_t>::Cons>(p.v());
        _stack.emplace_back(_call_any{&t, rest});
      }
    } else if (std::holds_alternative<_call_any>(_popped)) {
      const List<uint64_t> &t0 = *std::get<_call_any>(_popped).t0;
      auto [_, rest] = std::move(std::get<_call_any>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_first_matches{rest, t0});
      _stack.emplace_back(_call{&t0, crane_raw(rest)});
    } else if (std::holds_alternative<_after_first_matches>(_popped)) {
      auto [rest, t0] = std::move(std::get<_after_first_matches>(_popped));
      _stack.pop_back();
      bool _tmp2 = _result;
      if (std::holds_alternative<List<uint64_t>::Nil>(t0.v())) {
        _result = _tmp2 || false;
      } else {
        const auto &[_, t1] = std::get<List<uint64_t>::Cons>(t0.v());
        _stack.emplace_back(_after_second_any{_tmp2});
        _stack.emplace_back(_call_any{t1.get(), std::move(rest)});
      }
    } else {
      auto [matches_result] = std::move(std::get<_after_second_any>(_popped));
      _stack.pop_back();
      _result = matches_result || _result;
    }
  }
  return _result;
}

bool LoopifyLocalFixInFrame::matches2(const List<uint64_t> &p,
                                      const List<uint64_t> &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *t;
    const List<uint64_t> *p;
  };

  struct _call_any {
    const List<uint64_t> *t0;
    std::shared_ptr<List<uint64_t>> rest;
  };

  struct _after_first_matches2 {
    std::shared_ptr<List<uint64_t>> rest;
    List<uint64_t> t0;
  };

  struct _after_second_any {
    std::shared_ptr<List<uint64_t>> rest;
    bool matches2_result;
    const List<uint64_t> *t1;
  };

  struct _after_third_any {
    bool matches2_result;
    bool any_result;
  };

  using _frame = std::variant<_call, _call_any, _after_first_matches2,
                              _after_second_any, _after_third_any>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t, &p});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &t = *std::get<_call>(_popped).t;
      const List<uint64_t> &p = *std::get<_call>(_popped).p;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(p.v())) {
        if (std::holds_alternative<List<uint64_t>::Nil>(t.v())) {
          _result = true;
        } else {
          _result = false;
        }
      } else {
        const auto &[_, rest] = std::get<List<uint64_t>::Cons>(p.v());
        _stack.emplace_back(_call_any{&t, rest});
      }
    } else if (std::holds_alternative<_call_any>(_popped)) {
      const List<uint64_t> &t0 = *std::get<_call_any>(_popped).t0;
      auto [_, rest] = std::move(std::get<_call_any>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_first_matches2{rest, t0});
      _stack.emplace_back(_call{&t0, crane_raw(rest)});
    } else if (std::holds_alternative<_after_first_matches2>(_popped)) {
      auto [rest, t0] = std::move(std::get<_after_first_matches2>(_popped));
      _stack.pop_back();
      bool _tmp4 = _result;
      if (std::holds_alternative<List<uint64_t>::Nil>(t0.v())) {
        _result = _tmp4 || false;
      } else {
        const auto &[_, t1] = std::get<List<uint64_t>::Cons>(t0.v());
        _stack.emplace_back(_after_second_any{rest, _tmp4, t1.get()});
        _stack.emplace_back(_call_any{t1.get(), std::move(rest)});
      }
    } else if (std::holds_alternative<_after_second_any>(_popped)) {
      const List<uint64_t> &t1 = *std::get<_after_second_any>(_popped).t1;
      auto [rest, matches2_result, _] =
          std::move(std::get<_after_second_any>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_third_any{matches2_result, _result});
      _stack.emplace_back(_call_any{&t1, std::move(rest)});
    } else {
      auto [matches2_result, any_result] =
          std::move(std::get<_after_third_any>(_popped));
      _stack.pop_back();
      _result = matches2_result || any_result || _result;
    }
  }
  return _result;
}
