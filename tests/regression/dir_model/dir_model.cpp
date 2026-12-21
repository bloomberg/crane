#include "dir_model.h"

bool DirModelTest::same_text(std::string_view a, std::string_view b) {
  switch (static_cast<Comparison>((a < b) + 2 * (a > b))) {
  case Comparison::EQ: {
    return true;
  }
  default: {
    return false;
  }
  }
}

bool DirModelTest::same_texts(const List<std::string> &a,
                              const List<std::string> &b) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<std::string> *b;
    const List<std::string> *a;
  };

  struct _after_same_texts {
    std::string x;
    std::string y;
  };

  using _frame = std::variant<_call, _after_same_texts>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&b, &a});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<std::string> &b = *std::get<_call>(_popped).b;
      const List<std::string> &a = *std::get<_call>(_popped).a;
      _stack.pop_back();
      if (std::holds_alternative<List<std::string>::Nil>(a.v())) {
        if (std::holds_alternative<List<std::string>::Nil>(b.v())) {
          _result = true;
        } else {
          _result = false;
        }
      } else {
        const auto &[x, a0] = std::get<List<std::string>::Cons>(a.v());
        if (std::holds_alternative<List<std::string>::Nil>(b.v())) {
          _result = false;
        } else {
          const auto &[y, b0] = std::get<List<std::string>::Cons>(b.v());
          _stack.emplace_back(_after_same_texts{x, y});
          _stack.emplace_back(_call{b0.get(), a0.get()});
        }
      }
    } else {
      auto [x, y] = std::move(std::get<_after_same_texts>(_popped));
      _stack.pop_back();
      _result = same_text(std::string_view{x}, std::string_view{y}) && _result;
    }
  }
  return _result;
}

List<std::string> DirModelTest::put_in_order(const std::string &x,
                                             const List<std::string> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::string>> _root{};
  std::shared_ptr<List<std::string>> *_write = nullptr;
  const List<std::string> *cur_l = &l;
  while (const auto *c = std::get_if<List<std::string>::Cons>(&cur_l->v())) {
    const auto &[y, r] = *c;
    switch (static_cast<Comparison>(
                ((std::string_view{x}) < (std::string_view{y})) +
                2 * ((std::string_view{x}) > (std::string_view{y})))) {
    case Comparison::GT: {
      auto _cell = List<std::string>::Cons(y, nullptr);
      List<std::string> &_node =
          _write ? *(*_write =
                         std::make_shared<List<std::string>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<std::string>::Cons>(_node.v_mut()).l;
      cur_l = r.get();
      continue;
      break;
    }
    default: {
      auto _value = List<std::string>::cons(x, crane::shared_child(cur_l));
      (_write ? *(*_write =
                      std::make_shared<List<std::string>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }
    }
  }
  auto _value = List<std::string>::cons(x, List<std::string>::nil());
  (_write ? *(*_write = std::make_shared<List<std::string>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<std::string> DirModelTest::in_order(const List<std::string> &l) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<std::string> *l;
  };

  struct _after_in_order {
    std::string x;
  };

  using _frame = std::variant<_call, _after_in_order>;
  List<std::string> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<std::string> &l = *std::get<_call>(_popped).l;
      _stack.pop_back();
      if (std::holds_alternative<List<std::string>::Nil>(l.v())) {
        _result = List<std::string>::nil();
      } else {
        const auto &[x, l0] = std::get<List<std::string>::Cons>(l.v());
        _stack.emplace_back(_after_in_order{x});
        _stack.emplace_back(_call{l0.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_in_order>(_popped));
      _stack.pop_back();
      _result = put_in_order(x, _result);
    }
  }
  return _result;
}

std::string DirModelTest::within_root(std::string_view root, std::string s) {
  int64_t n = static_cast<int64_t>(root.size());
  if (same_text(
          std::string_view{
              0uz <= std::string_view{s}.size() ? std::string(std::string_view{
                                                      s}.substr(
                                                      0uz,
                                                      static_cast<std::size_t>(
                                                          n)))
                                                : std::string()},
          root)) {
    return (
        "@" +
        (static_cast<std::size_t>(n) <=
         std::string_view{s}.size() ? std::string(std::string_view{s}.substr(
                                          static_cast<std::size_t>(n),
                                          static_cast<std::size_t>(static_cast<
                                              int64_t>((
                                              static_cast<uint64_t>(static_cast<
                                                  int64_t>(
                                                  std::string_view{s}.size())) -
                                              static_cast<uint64_t>(n)) &
                                                       UINT64_C(
                                                           9223372036854775807)))))
                                    : std::string()))
        .substr(0, 16777211);
  }
  return s;
}

DirModelTest::answer DirModelTest::text(const std::optional<std::string> &s) {
  return s.has_value() ? answer::text(*s) : answer::nothing();
}

DirModelTest::answer
DirModelTest::text_within(std::string_view root,
                          const std::optional<std::string> &s) {
  return s.has_value() ? answer::text(within_root(root, *s))
                       : answer::nothing();
}

DirModelTest::answer DirModelTest::close_opened(
    const std::optional<std::shared_ptr<std::fstream>> &o) {
  if (o.has_value()) {
    const std::shared_ptr<std::fstream> &f = *o;
    f->close();
    return answer::did(true);
  }
  return answer::did(false);
}

std::optional<uint64_t> DirModelTest::replay_from(
    const List<std::pair<DirModelTest::op, DirModelTest::answer>> &l,
    uint64_t n) {
  const List<std::pair<DirModelTest::op, DirModelTest::answer>> *cur_l = &l;
  while (const auto *c = std::get_if<
             List<std::pair<DirModelTest::op, DirModelTest::answer>>::Cons>(
             &cur_l->v())) {
    const auto &[p, l0] = *c;
    const auto &[o, a] = p;
    DirModelTest::answer b = o.do_op();
    if (a.same(std::move(b))) {
      ++n;
      cur_l = l0.get();
    } else {
      return std::make_optional<uint64_t>(n);
    }
  }
  return std::optional<uint64_t>();
}

std::optional<uint64_t> DirModelTest::replay(uint64_t i) {
  return replay_from(
      ListDef::nth<List<std::pair<DirModelTest::op, DirModelTest::answer>>>(
          i, scripts,
          List<std::pair<DirModelTest::op, DirModelTest::answer>>::nil()),
      0);
}

std::optional<uint64_t> Scripts::replay(uint64_t i) {
  return DirModelTest::replay(i);
}

bool Bool::eqb(bool b1, bool b2) {
  if (b1) {
    return b2;
  }
  return !b2;
}
