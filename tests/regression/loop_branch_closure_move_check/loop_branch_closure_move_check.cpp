#include "loop_branch_closure_move_check.h"

uint64_t LoopBranchClosureMoveCheck::g(List<uint64_t> l, List<uint64_t> a) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    List<uint64_t> l;
  };

  struct _after_g {};

  using _frame = std::variant<_call, _after_g>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{std::move(l)});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 7;
      } else {
        const auto &[h, r] = std::get<List<uint64_t>::Cons>(l.v());
        if (Nat::even(h)) {
          _result =
              hd_or<crane::fn<uint64_t(uint64_t)>>(
                  [](uint64_t k) { return k; },
                  List<crane::fn<uint64_t(uint64_t)>>::cons(
                      [=, a = std::move(a)](uint64_t y) {
                        return y + a.length() * UINT64_C(5) + UINT64_C(5);
                      },
                      List<crane::fn<uint64_t(uint64_t)>>::cons(
                          [=](uint64_t y) {
                            auto go = [&](const List<uint64_t> &m,
                                          uint64_t acc) -> uint64_t {
                              const List<uint64_t> *cur_m = &m;
                              while (const auto *c =
                                         std::get_if<List<uint64_t>::Cons>(
                                             &cur_m->v())) {
                                const auto &[_, m_] = *c;
                                cur_m = m_.get();
                              }
                              return acc;
                            };
                            return go(l, y);
                          },
                          List<crane::fn<uint64_t(uint64_t)>>::nil())))(
                  UINT64_C(1));
        } else {
          _stack.emplace_back(_after_g{});
          _stack.emplace_back(_call{*r});
        }
      }
    } else {
      _stack.pop_back();
      uint64_t _tmp1 = _result;
      auto go2 = [&](const List<uint64_t> &m) -> uint64_t {
        const List<uint64_t> *cur_m = &m;
        while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_m->v())) {
          const auto &[_, m_] = *c;
          cur_m = m_.get();
        }
        return _tmp1;
      };
      _result = go2(List<uint64_t>::nil());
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
