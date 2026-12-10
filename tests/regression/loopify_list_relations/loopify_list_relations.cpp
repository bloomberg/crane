#include "loopify_list_relations.h"

bool LoopifyListRelations::is_prefix_of(const List<uint64_t> &l1,
                                        const List<uint64_t> &l2) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l2;
    const List<uint64_t> *l1;
  };

  struct _after_is_prefix_of {
    uint64_t x;
    uint64_t y;
  };

  using _frame = std::variant<_call, _after_is_prefix_of>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l2, &l1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l2 = *std::get<_call>(_popped).l2;
      const List<uint64_t> &l1 = *std::get<_call>(_popped).l1;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
        _result = true;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l1.v());
        if (std::holds_alternative<List<uint64_t>::Nil>(l2.v())) {
          _result = false;
        } else {
          const auto &[y, ys] = std::get<List<uint64_t>::Cons>(l2.v());
          _stack.emplace_back(_after_is_prefix_of{x, y});
          _stack.emplace_back(_call{ys.get(), xs.get()});
        }
      }
    } else {
      auto [x, y] = std::move(std::get<_after_is_prefix_of>(_popped));
      _stack.pop_back();
      _result = x == y && _result;
    }
  }
  return _result;
}

bool LoopifyListRelations::is_suffix_of(const List<uint64_t> &l1,
                                        const List<uint64_t> &l2) {
  uint64_t len1 = l1.length();
  uint64_t len2 = l2.length();
  if (len2 < len1) {
    return false;
  }
  uint64_t diff = crane::saturating_sub(len2, len1);
  List<uint64_t> suffix;
  auto drop = [&](const List<uint64_t> &xs) -> List<uint64_t> {
    const List<uint64_t> *cur_xs = &xs;
    uint64_t cur_n = diff;
    while (cur_n != 0) {
      if (std::holds_alternative<List<uint64_t>::Nil>(cur_xs->v())) {
        return List<uint64_t>::nil();
      } else {
        const auto &[_, ys] = std::get<List<uint64_t>::Cons>(cur_xs->v());
        cur_xs = ys.get();
        --cur_n;
      }
    }
    return *cur_xs;
  };
  suffix = drop(l2);
  const List<uint64_t> *cur_b = &suffix;
  const List<uint64_t> *cur_a = &l1;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_a->v())) {
    const auto &[x, xs] = *c;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_b->v())) {
      return false;
    } else {
      const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_b->v());
      if (x == y) {
        cur_b = ys.get();
        cur_a = xs.get();
      } else {
        return false;
      }
    }
  }
  if (std::holds_alternative<List<uint64_t>::Nil>(cur_b->v())) {
    return true;
  }
  return false;
}

bool LoopifyListRelations::is_infix_of_aux(const List<uint64_t> &needle,
                                           const List<uint64_t> &haystack) {
  const List<uint64_t> *cur_haystack = &haystack;
  while (const auto *c =
             std::get_if<List<uint64_t>::Cons>(&cur_haystack->v())) {
    const auto &[_, ys] = *c;
    if (is_prefix_of(needle, *cur_haystack)) {
      return true;
    }
    cur_haystack = ys.get();
  }
  if (std::holds_alternative<List<uint64_t>::Nil>(needle.v())) {
    return true;
  }
  return false;
}

bool LoopifyListRelations::is_infix_of(const List<uint64_t> &needle,
                                       const List<uint64_t> &haystack) {
  return is_infix_of_aux(needle, haystack);
}

List<uint64_t> LoopifyListRelations::find_sublists_aux(
    const List<uint64_t> &needle, const List<uint64_t> &haystack,
    uint64_t idx) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_haystack = &haystack;
  while (const auto *c =
             std::get_if<List<uint64_t>::Cons>(&cur_haystack->v())) {
    const auto &[_, ys] = *c;
    if (is_prefix_of(needle, *cur_haystack)) {
      auto _cell = List<uint64_t>::Cons(idx, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    }
    ++idx;
    cur_haystack = ys.get();
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<uint64_t>
LoopifyListRelations::find_sublists(const List<uint64_t> &needle,
                                    const List<uint64_t> &haystack) {
  return find_sublists_aux(needle, haystack, 0);
}

bool LoopifyListRelations::list_eq(const List<uint64_t> &l1,
                                   const List<uint64_t> &l2) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const List<uint64_t> *l2;
    const List<uint64_t> *l1;
  };

  struct _after_list_eq {
    uint64_t x;
    uint64_t y;
  };

  using _frame = std::variant<_call, _after_list_eq>;
  bool _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l2, &l1});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const List<uint64_t> &l2 = *std::get<_call>(_popped).l2;
      const List<uint64_t> &l1 = *std::get<_call>(_popped).l1;
      _stack.pop_back();
      if (std::holds_alternative<List<uint64_t>::Nil>(l1.v())) {
        if (std::holds_alternative<List<uint64_t>::Nil>(l2.v())) {
          _result = true;
        } else {
          _result = false;
        }
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l1.v());
        if (std::holds_alternative<List<uint64_t>::Nil>(l2.v())) {
          _result = false;
        } else {
          const auto &[y, ys] = std::get<List<uint64_t>::Cons>(l2.v());
          _stack.emplace_back(_after_list_eq{x, y});
          _stack.emplace_back(_call{ys.get(), xs.get()});
        }
      }
    } else {
      auto [x, y] = std::move(std::get<_after_list_eq>(_popped));
      _stack.pop_back();
      _result = x == y && _result;
    }
  }
  return _result;
}

uint64_t LoopifyListRelations::list_compare(const List<uint64_t> &l1,
                                            const List<uint64_t> &l2) {
  const List<uint64_t> *cur_l2 = &l2;
  const List<uint64_t> *cur_l1 = &l1;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l1->v())) {
    const auto &[x, xs] = *c;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
      return 2;
    }
    const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
    if (x < y) {
      return 1;
    }
    if (y < x) {
      return 2;
    }
    cur_l2 = ys.get();
    cur_l1 = xs.get();
  }
  if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
    return 0;
  }
  return 1;
}

List<std::pair<uint64_t, uint64_t>>
LoopifyListRelations::zip(const List<uint64_t> &l1, const List<uint64_t> &l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::pair<uint64_t, uint64_t>>> _root{};
  std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> *_write = nullptr;
  const List<uint64_t> *cur_l2 = &l2;
  const List<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
      auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
      auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
    auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(std::make_pair(x, y),
                                                           nullptr);
    List<std::pair<uint64_t, uint64_t>> &_node = _write
        ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                std::move(_cell)))
        : _root.emplace(std::move(_cell));
    _write =
        &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
    cur_l2 = ys.get();
    cur_l1 = xs.get();
  }
  return std::move(*_root);
}

List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>
LoopifyListRelations::zip3(const List<uint64_t> &l1, const List<uint64_t> &l2,
                           const List<uint64_t> &l3) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::pair<std::pair<uint64_t, uint64_t>,
                               uint64_t>>> _root{};
  std::shared_ptr<List<std::pair<std::pair<uint64_t, uint64_t>,
                                 uint64_t>>> *_write = nullptr;
  const List<uint64_t> *cur_l3 = &l3;
  const List<uint64_t> *cur_l2 = &l2;
  const List<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
      auto _value =
          List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::nil();
      (_write ? *(*_write = std::make_shared<
                      List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
      auto _value =
          List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::nil();
      (_write ? *(*_write = std::make_shared<
                      List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l3->v())) {
      auto _value =
          List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::nil();
      (_write ? *(*_write = std::make_shared<
                      List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[z, zs] = std::get<List<uint64_t>::Cons>(cur_l3->v());
    auto _cell = List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::Cons(
        std::make_pair(std::make_pair(x, y), z), nullptr);
    List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>> &_node = _write
        ? *(*_write = std::make_shared<
                List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>>(
                std::move(_cell)))
        : _root.emplace(std::move(_cell));
    _write =
        &std::get<
            List<std::pair<std::pair<uint64_t, uint64_t>, uint64_t>>::Cons>(
            _node.v_mut())
            .l;
    cur_l3 = zs.get();
    cur_l2 = ys.get();
    cur_l1 = xs.get();
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyListRelations::interleave(const List<uint64_t> &l1,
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
    }
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
      auto _value = *cur_l1;
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
    auto _cell = List<uint64_t>::Cons(
        x, std::make_shared<List<uint64_t>>(List<uint64_t>::Cons(y, nullptr)));
    List<uint64_t> &_node =
        _write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<List<uint64_t>::Cons>(
            std::get<List<uint64_t>::Cons>(_node.v_mut()).l->v_mut())
            .l;
    cur_l2 = ys.get();
    cur_l1 = xs.get();
  }
  return std::move(*_root);
}

List<uint64_t>
LoopifyListRelations::merge_fuel(uint64_t fuel, const List<uint64_t> &l1,
                                 const List<uint64_t> &l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l2 = &l2;
  const List<uint64_t> *cur_l1 = &l1;
  while (true) {
    if (fuel == 0) {
      auto _value = List<uint64_t>::nil();
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t fuel_ = fuel - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l1->v())) {
      auto _value = *cur_l2;
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l1->v());
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
      auto _value = *cur_l1;
      (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    const auto &[y, ys] = std::get<List<uint64_t>::Cons>(cur_l2->v());
    if (x <= y) {
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l2 = &*cur_l2;
      cur_l1 = xs.get();
    } else {
      auto _cell = List<uint64_t>::Cons(y, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
      cur_l2 = ys.get();
      cur_l1 = &*cur_l1;
    }
    fuel = fuel_;
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyListRelations::merge(const List<uint64_t> &l1,
                                           const List<uint64_t> &l2) {
  uint64_t len1 = l1.length();
  uint64_t len2 = l2.length();
  return merge_fuel(len1 + len2, l1, l2);
}

List<uint64_t> LoopifyListRelations::union_(const List<uint64_t> &l1,
                                            List<uint64_t> l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l1 = &l1;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l1->v())) {
    const auto &[x, xs] = *c;

    if (![&]() {
      auto member = [&](uint64_t y, const List<uint64_t> &ys) -> bool {
        // _stack holds the calls still to run and the work left after each.
        struct _call {
          const List<uint64_t> *ys;
        };

        struct _after_member {
          uint64_t z;
        };

        using _frame = std::variant<_call, _after_member>;
        bool _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{&ys});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            const List<uint64_t> &ys = *std::get<_call>(_popped).ys;
            _stack.pop_back();
            if (std::holds_alternative<List<uint64_t>::Nil>(ys.v())) {
              _result = false;
            } else {
              const auto &[z, zs] = std::get<List<uint64_t>::Cons>(ys.v());
              _stack.emplace_back(_after_member{z});
              _stack.emplace_back(_call{zs.get()});
            }
          } else {
            auto [z] = std::move(std::get<_after_member>(_popped));
            _stack.pop_back();
            _result = y == z || _result;
          }
        }
        return _result;
      };
      return member(x, l2);
    }()) {
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    }

    cur_l1 = xs.get();
  }
  auto _value = std::move(l2);
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

List<uint64_t> LoopifyListRelations::intersection(const List<uint64_t> &l1,
                                                  const List<uint64_t> &l2) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<uint64_t>> _root{};
  std::shared_ptr<List<uint64_t>> *_write = nullptr;
  const List<uint64_t> *cur_l1 = &l1;
  while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l1->v())) {
    const auto &[x, xs] = *c;

    if ([&]() {
      auto member = [&](uint64_t y, const List<uint64_t> &ys) -> bool {
        // _stack holds the calls still to run and the work left after each.
        struct _call {
          const List<uint64_t> *ys;
        };

        struct _after_member {
          uint64_t z;
        };

        using _frame = std::variant<_call, _after_member>;
        bool _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{&ys});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            const List<uint64_t> &ys = *std::get<_call>(_popped).ys;
            _stack.pop_back();
            if (std::holds_alternative<List<uint64_t>::Nil>(ys.v())) {
              _result = false;
            } else {
              const auto &[z, zs] = std::get<List<uint64_t>::Cons>(ys.v());
              _stack.emplace_back(_after_member{z});
              _stack.emplace_back(_call{zs.get()});
            }
          } else {
            auto [z] = std::move(std::get<_after_member>(_popped));
            _stack.pop_back();
            _result = y == z || _result;
          }
        }
        return _result;
      };
      return member(x, l2);
    }()) {
      auto _cell = List<uint64_t>::Cons(x, nullptr);
      List<uint64_t> &_node =
          _write ? *(*_write =
                         std::make_shared<List<uint64_t>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
    }

    cur_l1 = xs.get();
  }
  auto _value = List<uint64_t>::nil();
  (_write ? *(*_write = std::make_shared<List<uint64_t>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
