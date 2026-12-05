#include "loopify_nested_list_local_fix.h"

LoopifyNestedListLocalFix::mterm LoopifyNestedListLocalFix::h(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyNestedListLocalFix::mterm> _root{};
  std::shared_ptr<LoopifyNestedListLocalFix::mterm> *_write = nullptr;
  while (n != 0) {
    auto _cell = LoopifyNestedListLocalFix::mterm::MAdd(
        nullptr, std::make_shared<List<LoopifyNestedListLocalFix::mterm>>(
                     List<LoopifyNestedListLocalFix::mterm>::cons(
                         [&]() {
                           auto go = [&](const List<uint64_t> &l)
                               -> LoopifyNestedListLocalFix::mterm {
                             const List<uint64_t> *cur_l = &l;
                             while (const auto *c =
                                        std::get_if<List<uint64_t>::Cons>(
                                            &cur_l->v())) {
                               const auto &[_, r] = *c;
                               cur_l = r.get();
                             }
                             return mterm::mlit(1);
                           };
                           return go(List<uint64_t>::nil());
                         }(),
                         List<LoopifyNestedListLocalFix::mterm>::nil())));
    LoopifyNestedListLocalFix::mterm &_node =
        _write ? *(*_write = std::make_shared<LoopifyNestedListLocalFix::mterm>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<LoopifyNestedListLocalFix::mterm::MAdd>(_node.v_mut()).a0;
    --n;
  }
  auto _value = mterm::mlit(0);
  (_write ? *(*_write = std::make_shared<LoopifyNestedListLocalFix::mterm>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

LoopifyNestedListLocalFix::mterm LoopifyNestedListLocalFix::h2(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyNestedListLocalFix::mterm> _root{};
  std::shared_ptr<LoopifyNestedListLocalFix::mterm> *_write = nullptr;
  while (n != 0) {
    auto _cell = LoopifyNestedListLocalFix::mterm::MAdd(
        nullptr, std::make_shared<List<LoopifyNestedListLocalFix::mterm>>(
                     List<LoopifyNestedListLocalFix::mterm>::cons(
                         mterm::mlit(0),
                         List<LoopifyNestedListLocalFix::mterm>::cons(
                             mterm::mlit(0),
                             List<LoopifyNestedListLocalFix::mterm>::nil()))));
    LoopifyNestedListLocalFix::mterm &_node =
        _write ? *(*_write = std::make_shared<LoopifyNestedListLocalFix::mterm>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<LoopifyNestedListLocalFix::mterm::MAdd>(_node.v_mut()).a0;
    --n;
  }
  auto _value = mterm::mlit(0);
  (_write ? *(*_write = std::make_shared<LoopifyNestedListLocalFix::mterm>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t
LoopifyNestedListLocalFix::size(const LoopifyNestedListLocalFix::mterm &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyNestedListLocalFix::mterm *t;
  };

  struct _call_fold_right {
    const List<LoopifyNestedListLocalFix::mterm> *l0;
    uint64_t a0;
  };

  struct _after_first_size {
    std::shared_ptr<List<LoopifyNestedListLocalFix::mterm>> l;
  };

  struct _after_second_fold_right {
    uint64_t size_a;
  };

  struct _after_first_size_in_Cons {
    uint64_t a0;
    const List<LoopifyNestedListLocalFix::mterm> *l1;
  };

  struct _after_second_fold_right_in_Cons {
    uint64_t size_b;
  };

  using _frame = std::variant<
      _call, _call_fold_right, _after_first_size, _after_second_fold_right,
      _after_first_size_in_Cons, _after_second_fold_right_in_Cons>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyNestedListLocalFix::mterm &t = *std::get<_call>(_popped).t;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyNestedListLocalFix::mterm::MLit>(t.v())) {
        _result = 1;
      } else {
        const auto &[a, l] =
            std::get<LoopifyNestedListLocalFix::mterm::MAdd>(t.v());
        _stack.emplace_back(_after_first_size{l});
        _stack.emplace_back(_call{a.get()});
      }
    } else if (std::holds_alternative<_call_fold_right>(_popped)) {
      const List<LoopifyNestedListLocalFix::mterm> &l0 =
          *std::get<_call_fold_right>(_popped).l0;
      auto [_, a0] = std::move(std::get<_call_fold_right>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyNestedListLocalFix::mterm>::Nil>(
              l0.v())) {
        _result = a0;
      } else {
        const auto &[b, l1] =
            std::get<List<LoopifyNestedListLocalFix::mterm>::Cons>(l0.v());
        _stack.emplace_back(_after_first_size_in_Cons{a0, l1.get()});
        _stack.emplace_back(_call{&b});
      }
    } else if (std::holds_alternative<_after_first_size>(_popped)) {
      auto [l] = std::move(std::get<_after_first_size>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_fold_right{_result});
      _stack.emplace_back(_call_fold_right{crane_raw(l), UINT64_C(0)});
    } else if (std::holds_alternative<_after_second_fold_right>(_popped)) {
      auto [size_a] = std::move(std::get<_after_second_fold_right>(_popped));
      _stack.pop_back();
      _result = size_a + _result + 1;
    } else if (std::holds_alternative<_after_first_size_in_Cons>(_popped)) {
      const List<LoopifyNestedListLocalFix::mterm> &l1 =
          *std::get<_after_first_size_in_Cons>(_popped).l1;
      auto [a0, _] = std::move(std::get<_after_first_size_in_Cons>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_fold_right_in_Cons{_result});
      _stack.emplace_back(_call_fold_right{&l1, a0});
    } else {
      auto [size_b] =
          std::move(std::get<_after_second_fold_right_in_Cons>(_popped));
      _stack.pop_back();
      _result = size_b + _result;
    }
  }
  return _result;
}
