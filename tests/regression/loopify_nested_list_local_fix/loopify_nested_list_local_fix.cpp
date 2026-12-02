#include "loopify_nested_list_local_fix.h"

LoopifyNestedListLocalFix::mterm LoopifyNestedListLocalFix::h(uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<LoopifyNestedListLocalFix::mterm> _root{};
  std::shared_ptr<LoopifyNestedListLocalFix::mterm> *_write = nullptr;
  while (n != 0) {
    auto _cell = LoopifyNestedListLocalFix::mterm::MAdd(
        nullptr,
        std::make_shared<List<LoopifyNestedListLocalFix::mterm>>(
            List<LoopifyNestedListLocalFix::mterm>::cons(
                []() {
                  auto go = [](const List<uint64_t> &l)
                      -> LoopifyNestedListLocalFix::mterm {
                    // Tail recursion as a loop.
                    const List<uint64_t> *cur_l = &l;
                    while (true) {
                      if (std::holds_alternative<List<uint64_t>::Nil>(
                              cur_l->v())) {
                        return mterm::mlit(UINT64_C(1));
                      } else {
                        const auto &[_, r] =
                            std::get<List<uint64_t>::Cons>(cur_l->v());
                        cur_l = r.get();
                      }
                    }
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
    continue;
  }
  auto _value = mterm::mlit(UINT64_C(0));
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
        nullptr,
        std::make_shared<List<LoopifyNestedListLocalFix::mterm>>(
            List<LoopifyNestedListLocalFix::mterm>::cons(
                mterm::mlit(UINT64_C(0)),
                List<LoopifyNestedListLocalFix::mterm>::cons(
                    List<bool>::cons(true,
                                     List<bool>::nil())
                        .template fold_left<LoopifyNestedListLocalFix::mterm>(
                        [](LoopifyNestedListLocalFix::mterm acc, bool) {
                          return acc;
                        },
                        mterm::mlit(UINT64_C(0))),
                    List<LoopifyNestedListLocalFix::mterm>::nil()))));
    LoopifyNestedListLocalFix::mterm &_node =
        _write ? *(*_write = std::make_shared<LoopifyNestedListLocalFix::mterm>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<LoopifyNestedListLocalFix::mterm::MAdd>(_node.v_mut()).a0;
    --n;
    continue;
  }
  auto _value = mterm::mlit(UINT64_C(0));
  (_write ? *(*_write = std::make_shared<LoopifyNestedListLocalFix::mterm>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t
LoopifyNestedListLocalFix::size(const LoopifyNestedListLocalFix::mterm &t) {
  // Explicit stack for the non-tail recursion of size.
  struct _call {
    const LoopifyNestedListLocalFix::mterm *t;
  };

  struct _after_size {
    std::shared_ptr<List<LoopifyNestedListLocalFix::mterm>> l;
  };

  using _frame = std::variant<_call, _after_size>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const LoopifyNestedListLocalFix::mterm &t = *t_ptr;
      if (std::holds_alternative<LoopifyNestedListLocalFix::mterm::MLit>(t.v())) {
        _result = 1;
      } else {
        const auto &[a, l] =
            std::get<LoopifyNestedListLocalFix::mterm::MAdd>(t.v());
        const LoopifyNestedListLocalFix::mterm &a_value = *a;
        const List<LoopifyNestedListLocalFix::mterm> &l_value = *l;
        _stack.emplace_back(_after_size{l});
        _stack.emplace_back(_call{a.get()});
      }
    } else {
      auto [l] = std::move(std::get<_after_size>(_popped));
      _stack.pop_back();
      const List<LoopifyNestedListLocalFix::mterm> &l_value = *l;
      _result = _result + l_value.template fold_right<uint64_t>(
                              [](const LoopifyNestedListLocalFix::mterm &x,
                                 uint64_t acc) { return size(x) + acc; },
                              UINT64_C(0)) +
                1;
    }
  }
  return _result;
}
