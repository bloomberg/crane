#include "loopify_state_step_local_fix_arity.h"

uint64_t LoopifyStateStepLocalFixArity::f(uint64_t t0) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    uint64_t t0;
  };

  struct _after_f {
    List<uint64_t> z1;
  };

  using _frame = std::variant<_call, _after_f>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t0});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t0] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (t0 == 0) {
        _result = 0;
      } else {
        uint64_t u = t0 - 1;
        auto [_, z1] = [&]() {
          List<uint64_t> z = List<uint64_t>::nil();
          return std::make_pair(true, [&]() {
            auto go = [&](const List<uint64_t> &l,
                          const List<uint64_t> &) -> List<uint64_t> {
              const List<uint64_t> *cur_l = &l;
              while (const auto *c =
                         std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
                const auto &[_, r] = *c;
                cur_l = r.get();
              }
              return z;
            };
            return go(z, z);
          }());
        }();
        _stack.emplace_back(_after_f{std::move(z1)});
        _stack.emplace_back(_call{u});
      }
    } else {
      auto [z1] = std::move(std::get<_after_f>(_popped));
      _stack.pop_back();
      _result = std::make_pair(_result + 1, std::move(z1)).first;
    }
  }
  return _result;
}
