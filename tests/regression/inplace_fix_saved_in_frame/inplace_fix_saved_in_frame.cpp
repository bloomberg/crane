#include "inplace_fix_saved_in_frame.h"

List<List<uint64_t>>
InplaceFixSavedInFrame::insert_shift(uint64_t x, const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of insert_shift.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_insert_shift {
    List<uint64_t> l;
    uint64_t k;
    crane::fn<List<List<uint64_t>>(List<List<uint64_t>>)> map_k;
  };

  using _frame = std::variant<_call, _after_insert_shift>;
  List<List<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = List<List<uint64_t>>::cons(
            List<uint64_t>::cons(x, List<uint64_t>::nil()),
            List<List<uint64_t>>::nil());
      } else {
        const auto &[h, t] = std::get<List<uint64_t>::Cons>(l.v());
        const List<uint64_t> &t_value = *t;
        uint64_t k = h + x;
        auto map_k = [=](List<List<uint64_t>> lsts) -> List<List<uint64_t>> {
          // Explicit stack for the non-tail recursion of map_k.
          struct _call {
            List<List<uint64_t>> lsts;
          };

          struct _after_map_k {
            List<uint64_t> lst;
          };

          using _frame = std::variant<_call, _after_map_k>;
          List<List<uint64_t>> _result{};
          crane::small_vector<_frame> _stack;
          _stack.emplace_back(_call{std::move(lsts)});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              auto [lsts] = std::move(std::get<_call>(_popped));
              _stack.pop_back();
              if (std::holds_alternative<List<List<uint64_t>>::Nil>(
                      lsts.v_mut())) {
                _result = List<List<uint64_t>>::nil();
              } else {
                auto &[lst, rest] =
                    std::get<List<List<uint64_t>>::Cons>(lsts.v_mut());
                _stack.emplace_back(_after_map_k{std::move(lst)});
                _stack.emplace_back(_call{*rest});
              }
            } else {
              auto [lst] = std::move(std::get<_after_map_k>(_popped));
              _stack.pop_back();
              _result = List<List<uint64_t>>::cons(
                  List<uint64_t>::cons(k, std::move(lst)), std::move(_result));
            }
          }
          return _result;
        };
        _stack.emplace_back(_after_insert_shift{l, k, std::move(map_k)});
        _stack.emplace_back(_call{t.get()});
      }
    } else {
      auto [l, k, map_k] = std::move(std::get<_after_insert_shift>(_popped));
      _stack.pop_back();
      _result = List<List<uint64_t>>::cons(
          List<uint64_t>::cons(k, List<uint64_t>::cons(x, std::move(l))),
          map_k(std::move(_result)));
    }
  }
  return _result;
}

uint64_t InplaceFixSavedInFrame::sum_heads(const List<List<uint64_t>> &ls) {
  return ls.template fold_left<uint64_t>(
      [](uint64_t acc, const List<uint64_t> &l) -> uint64_t {
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
          return acc;
        } else {
          const auto &[h, _] = std::get<List<uint64_t>::Cons>(l.v());
          return acc + h;
        }
      },
      UINT64_C(0));
}
