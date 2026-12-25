#include "PairDerefValue.h"

#include "Datatypes.h"

namespace PairDerefValue {
bool NatKey::key_eq_dec(const Datatypes::Nat &n, const Datatypes::Nat &x0) {
  // _stack holds the calls still to run and the work left after each.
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
      const Datatypes::Nat &x0 = *std::get<_call>(_popped).x0;
      const Datatypes::Nat &n = *std::get<_call>(_popped).n;
      _stack.pop_back();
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

const Datatypes::List<Datatypes::List<Datatypes::Nat>> test_result =
    C::rhss_for(test_prods, Datatypes::Nat::s(Datatypes::Nat::o()));
} // namespace PairDerefValue
