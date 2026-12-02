#include "PairDerefValue.h"

#include "Datatypes.h"

namespace PairDerefValue {
bool NatKey::key_eq_dec(const Datatypes::Nat &n, const Datatypes::Nat &x0) {
  // Explicit stack for the non-tail recursion of key_eq_dec.
  struct _call {
    const Datatypes::Nat *x0;
    const Datatypes::Nat *n;
  };

  struct _after_key_eq_dec {};

  using _frame = std::variant<_call, _after_key_eq_dec>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&x0, &n});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [x0_ptr, n_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const Datatypes::Nat &x0 = *x0_ptr;
      const Datatypes::Nat &n = *n_ptr;
      if (std::holds_alternative<Datatypes::Nat::O>(n.v())) {
        if (std::holds_alternative<Datatypes::Nat::O>(x0.v())) {
          _result = true;
        } else {
          _result = false;
        }
      } else {
        const auto &[n0] = std::get<Datatypes::Nat::S>(n.v());
        if (std::holds_alternative<Datatypes::Nat::O>(x0.v())) {
          _result = false;
        } else {
          const auto &[n1] = std::get<Datatypes::Nat::S>(x0.v());
          _stack.emplace_back(_after_key_eq_dec{});
          _stack.emplace_back(_call{n1.get(), n0.get()});
        }
      }
    } else {
      _stack.pop_back();
      if (_result) {
        _result = true;
      } else {
        _result = false;
      }
    }
  }
  return _result;
}
} // namespace PairDerefValue
