#include "alias_slot.h"

AliasSlot::parts AliasSlot::expr_parts(const AliasSlot::expr &e,
                                       const List<String> &k) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto k_1 = crane::immortal(String::string0(
      Ascii::ascii0(true, true, false, true, false, true, false, false),
      String::emptystring()));
  static const auto k_2 = crane::immortal(String::string0(
      Ascii::ascii0(true, false, false, true, false, true, false, false),
      String::emptystring()));
  static const auto k_3 = crane::immortal(String::string0(
      Ascii::ascii0(false, false, false, true, false, true, false, false),
      String::emptystring()));

  // Explicit stack for the non-tail recursion of expr_parts.
  struct _call {
    List<String> k;
    const AliasSlot::expr *e;
  };

  struct _after_first_expr_parts {
    const AliasSlot::expr *a;
  };

  struct _after_second_expr_parts {};

  using _frame =
      std::variant<_call, _after_first_expr_parts, _after_second_expr_parts>;
  AliasSlot::parts _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{k, &e});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (crane::holds_alternative<_call>(_popped)) {
      auto [k, e_ptr] = std::move(crane::get<_call>(_popped));
      _stack.pop_back();
      const AliasSlot::expr &e = *e_ptr;
      if (crane::holds_alternative<AliasSlot::expr::ELit>(e.v())) {
        const auto &[s] = crane::get<AliasSlot::expr::ELit>(e.v());
        _result = List<String>::cons(s, std::move(k));
      } else {
        const auto &[a, b] = crane::get<AliasSlot::expr::EAdd>(e.v());
        _stack.emplace_back(_after_first_expr_parts{a.get()});
        _stack.emplace_back(_call{std::move(k), b.get()});
      }
    } else if (crane::holds_alternative<_after_first_expr_parts>(_popped)) {
      auto [a_ptr] = std::move(crane::get<_after_first_expr_parts>(_popped));
      _stack.pop_back();
      const AliasSlot::expr &a = *a_ptr;
      List<String> rest = List<String>::cons(k_1, std::move(_result));
      if (crane::holds_alternative<AliasSlot::expr::ELit>(a.v())) {
        _stack.emplace_back(_call{std::move(rest), &a});
      } else {
        _stack.emplace_back(_after_second_expr_parts{});
        _stack.emplace_back(_call{List<String>::cons(k_2, std::move(rest)),
                                  &a});
      }
    } else {
      _stack.pop_back();
      _result = List<String>::cons(k_3, std::move(_result));
    }
  }
  return _result;
}

AliasSlot::parts AliasSlot::comma_parts(const List<String> &xs,
                                        List<String> k) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto k_1 = crane::immortal(String::string0(
      Ascii::ascii0(false, false, true, true, false, true, false, false),
      String::emptystring()));
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<AliasSlot::parts> _root{};
  crane::shared_box<AliasSlot::parts> *_write = nullptr;
  const List<String> *cur_xs = &xs;
  while (true) {
    if (crane::holds_alternative<List<String>::Nil>(cur_xs->v())) {
      auto _value = std::move(k);
      (_write ? *(*_write = crane::shared_box<AliasSlot::parts>::make(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, r] = crane::get<List<String>::Cons>(cur_xs->v());
      auto _cell = List<String>::Cons(x, crane::shared_box<List<String>>::make(
                                             List<String>::Cons(k_1, nullptr)));
      AliasSlot::parts &_node =
          _write ? *(*_write = crane::shared_box<AliasSlot::parts>::make(
                         std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write =
          &crane::get<List<String>::Cons>(
              crane::get<List<String>::Cons>(_node.v_mut()).l->v_mut())
              .l;
      cur_xs = r.get();
      continue;
    }
  }
  return std::move(*_root);
}

AliasSlot::line AliasSlot::line_of(const AliasSlot::expr &e) {
  return line{UINT64_C(2), expr_parts(e, List<String>::nil())};
}

uint64_t AliasSlot::count(const AliasSlot::expr &e) {
  return line_of(e).l_text.length();
}
