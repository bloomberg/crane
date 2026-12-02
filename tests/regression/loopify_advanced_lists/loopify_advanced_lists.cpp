#include "loopify_advanced_lists.h"

uint64_t LoopifyAdvancedLists::product(const List<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of product.
  struct _call {
    const List<uint64_t> *l;
  };

  struct _after_product {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_product>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
        _result = 1;
      } else {
        const auto &[x, xs] = std::get<List<uint64_t>::Cons>(l.v());
        _stack.emplace_back(_after_product{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_product>(_popped));
      _stack.pop_back();
      _result = x * _result;
    }
  }
  return _result;
}

List<uint64_t> LoopifyAdvancedLists::compress(const List<uint64_t> &l) {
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
      auto &&_sv0 = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        auto _value = List<uint64_t>::cons(x, List<uint64_t>::nil());
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, _] = std::get<List<uint64_t>::Cons>(_sv0.v());
        if (x == y) {
          cur_l = xs.get();
          continue;
        }
        auto _cell = List<uint64_t>::Cons(x, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = xs.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyAdvancedLists::pairwise_sum(const List<uint64_t> &l) {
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
      auto &&_sv0 = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        auto _value = List<uint64_t>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<uint64_t>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, rest] = std::get<List<uint64_t>::Cons>(_sv0.v());
        auto _cell = List<uint64_t>::Cons(x + y, nullptr);
        List<uint64_t> &_node =
            _write ? *(*_write =
                           std::make_shared<List<uint64_t>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<List<uint64_t>::Cons>(_node.v_mut()).l;
        cur_l = rest.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<std::pair<uint64_t, uint64_t>>
LoopifyAdvancedLists::group_pairs(const List<uint64_t> &l) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<std::pair<uint64_t, uint64_t>>> _root{};
  std::shared_ptr<List<std::pair<uint64_t, uint64_t>>> *_write = nullptr;
  const List<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
      (_write ? *(*_write =
                      std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                          std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[x, xs] = std::get<List<uint64_t>::Cons>(cur_l->v());
      auto &&_sv0 = *xs;
      if (std::holds_alternative<List<uint64_t>::Nil>(_sv0.v())) {
        auto _value = List<std::pair<uint64_t, uint64_t>>::nil();
        (_write ? *(*_write =
                        std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                            std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[y, rest] = std::get<List<uint64_t>::Cons>(_sv0.v());
        auto _cell = List<std::pair<uint64_t, uint64_t>>::Cons(
            std::make_pair(x, y), nullptr);
        List<std::pair<uint64_t, uint64_t>> &_node = _write
            ? *(*_write = std::make_shared<List<std::pair<uint64_t, uint64_t>>>(
                    std::move(_cell)))
            : _root.emplace(std::move(_cell));
        _write =
            &std::get<List<std::pair<uint64_t, uint64_t>>::Cons>(_node.v_mut()).l;
        cur_l = rest.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

List<uint64_t> LoopifyAdvancedLists::interleave(const List<uint64_t> &l1,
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
LoopifyAdvancedLists::concat_lists(const List<List<uint64_t>> &ll) {
  // Explicit stack for the non-tail recursion of concat_lists.
  struct _call {
    const List<List<uint64_t>> *ll;
  };

  struct _after_concat_lists {
    List<uint64_t> l;
  };

  using _frame = std::variant<_call, _after_concat_lists>;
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
        const auto &[l, rest] = std::get<List<List<uint64_t>>::Cons>(ll.v());
        _stack.emplace_back(_after_concat_lists{l});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [l] = std::move(std::get<_after_concat_lists>(_popped));
      _stack.pop_back();
      _result = l.app(std::move(_result));
    }
  }
  return _result;
}
