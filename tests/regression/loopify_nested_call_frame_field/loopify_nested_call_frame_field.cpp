#include "loopify_nested_call_frame_field.h"

List<uint64_t>
LoopifyNestedCallFrameField::g(const List<std::pair<uint64_t, bool>> &l,
                               const List<uint64_t> &a) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    List<uint64_t> a;
    const List<std::pair<uint64_t, bool>> *l;
  };

  struct _after_first_g {
    List<uint64_t> a;
    std::shared_ptr<List<std::pair<uint64_t, bool>>> r;
  };

  struct _after_second_g {
    List<uint64_t> a;
    std::shared_ptr<List<std::pair<uint64_t, bool>>> r;
  };

  using _frame = std::variant<_call, _after_first_g, _after_second_g>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{a, &l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<std::pair<uint64_t, bool>> &l = *std::get<_call>(_popped).l;
      auto [a, _] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<std::pair<uint64_t, bool>>::Nil>(l.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[h, r] =
            std::get<List<std::pair<uint64_t, bool>>::Cons>(l.v());
        const List<std::pair<uint64_t, bool>> &r_value = *r;
        const auto &[_, _] = h;
        _stack.emplace_back(_after_first_g{a, r});
        _stack.emplace_back(_call{std::move(a), r.get()});
      }
    } else if (std::holds_alternative<_after_first_g>(_popped)) {
      auto [a, r] = std::move(std::get<_after_first_g>(_popped));
      _stack.pop_back();
      const List<std::pair<uint64_t, bool>> &r_value = *r;
      List<uint64_t> _tmp3 = std::move(_result);
      _stack.emplace_back(_after_second_g{std::move(a), r});
      _stack.emplace_back(_call{std::move(_tmp3), crane_raw(r)});
    } else {
      auto [a, r] = std::move(std::get<_after_second_g>(_popped));
      _stack.pop_back();
      const List<std::pair<uint64_t, bool>> &r_value = *r;
      _result = _result.filter([=, r_value = r_value, a = std::move(a)](
          uint64_t y) { return g(r_value, g(r_value, a)).length() == y; });
    }
  }
  return _result;
}
