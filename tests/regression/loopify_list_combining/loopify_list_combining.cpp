#include "loopify_list_combining.h"

List<uint64_t> LoopifyListCombining::append(const List<uint64_t> &a,
                                            List<uint64_t> b) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_a = &a;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_a->v())) {
      auto _value = std::move(b);
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[h, t] = std::get<List<uint64_t>::Cons>(cur_a->v());
      auto _cell = List<uint64_t>::Cons(h, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_a = t.get();
      continue;
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyListCombining::intersperse(uint64_t sep,
                                                 const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
        auto _value = List<uint64_t>::cons(x, List<uint64_t>::nil());
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        auto _cell =
            List<uint64_t>::Cons(x, std::make_shared<List<uint64_t>>(
                                        List<uint64_t>::Cons(sep, nullptr)));
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<uint64_t>::Cons>(
                std::get<List<uint64_t>::Cons>(_node.v_mut()).l->v_mut())
                .l;
        cur_l = xs.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t>
LoopifyListCombining::intercalate(const List<uint64_t> &sep,
                                  const List<List<uint64_t>> &ll) {
  // Explicit stack for the non-tail recursion of intercalate.
  struct _call {
    const List<List<uint64_t>> *ll;
  };

  struct _after_intercalate {
    List<uint64_t> x;
  };

  using _frame = std::variant<_call, _after_intercalate>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&ll});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [ll_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<List<uint64_t>> &ll = *ll_ptr;
      if (std::holds_alternative<List<List<uint64_t>>::Nil>(ll.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[x, xs] = std::get<List<List<uint64_t>>::Cons>(ll.v());
        auto &&_sv = *xs;
        if (std::holds_alternative<List<List<uint64_t>>::Nil>(_sv.v())) {
          _result = std::move(x);
        } else {
          _stack.emplace_back(_after_intercalate{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_intercalate>(_popped));
      _stack.pop_back();
      _result = append(x, append(sep, std::move(_result)));
    }
  }
  return _result;
}

List<uint64_t> LoopifyListCombining::concat(const List<List<uint64_t>> &ll) {
  // Explicit stack for the non-tail recursion of concat.
  struct _call {
    const List<List<uint64_t>> *ll;
  };

  struct _after_concat {
    List<uint64_t> x;
  };

  using _frame = std::variant<_call, _after_concat>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&ll});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [ll_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<List<uint64_t>> &ll = *ll_ptr;
      if (std::holds_alternative<List<List<uint64_t>>::Nil>(ll.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[x, xs] = std::get<List<List<uint64_t>>::Cons>(ll.v());
        _stack.emplace_back(_after_concat{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_concat>(_popped));
      _stack.pop_back();
      _result = append(x, std::move(_result));
    }
  }
  return _result;
}

List<uint64_t> LoopifyListCombining::mapcat(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of mapcat.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_mapcat {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_mapcat>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_mapcat{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_mapcat>(_popped));
      _stack.pop_back();
      _result = append(
          List<uint64_t>::cons(x,
                               List<uint64_t>::cons(x, List<uint64_t>::nil())),
          std::move(_result));
    }
  }
  return _result;
}

List<uint64_t> LoopifyListCombining::interleave_two(const List<uint64_t> &l1,
                                                    const List<uint64_t> &l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l2 = &l2;
  const List<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
      auto _value = *cur_l2;
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
        auto _value = *cur_l1;
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
        auto _cell =
            List<uint64_t>::Cons(x, std::make_shared<List<uint64_t>>(
                                        List<uint64_t>::Cons(y, nullptr)));
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<uint64_t>::Cons>(
                std::get<List<uint64_t>::Cons>(_node.v_mut()).l->v_mut())
                .l;
        cur_l2 = ys.get();
        cur_l1 = xs.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t>
LoopifyListCombining::concat_sep(uint64_t sep, const List<List<uint64_t>> &ll) {
  // Explicit stack for the non-tail recursion of concat_sep.
  struct _call {
    const List<List<uint64_t>> *ll;
  };

  struct _after_concat_sep {
    List<uint64_t> x;
  };

  using _frame = std::variant<_call, _after_concat_sep>;
  List<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&ll});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [ll_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<List<uint64_t>> &ll = *ll_ptr;
      if (std::holds_alternative<List<List<uint64_t>>::Nil>(ll.v())) {
        _result = List<uint64_t>::nil();
      } else {
        const auto &[x, xs] = std::get<List<List<uint64_t>>::Cons>(ll.v());
        auto &&_sv = *xs;
        if (std::holds_alternative<List<List<uint64_t>>::Nil>(_sv.v())) {
          _result = std::move(x);
        } else {
          _stack.emplace_back(_after_concat_sep{x});
          _stack.emplace_back(_call{xs.get()});
        }
      }
    } else {
      auto [x] = std::move(std::get<_after_concat_sep>(_popped));
      _stack.pop_back();
      _result = append(x, List<uint64_t>::cons(sep, std::move(_result)));
    }
  }
  return _result;
}
