#include "mem_safety_probe.h"

MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe::build_adders(
    const MemSafetyProbe::mylist<MemSafetyProbe::tree> &trees) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>>> _root{};
  std::shared_ptr<MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>>> *_write =
      nullptr;
  const MemSafetyProbe::mylist<MemSafetyProbe::tree> *cur_trees = &trees;
  while (const auto *m =
             std::get_if<MemSafetyProbe::mylist<MemSafetyProbe::tree>::Mycons>(
                 &cur_trees->v())) {
    const auto &[t, rest] = *m;
    auto _cell = MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
        [=, t = t](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); },
        nullptr);
    MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>> &_node =
        _write ? *(*_write = std::make_shared<
                       MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>>>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            _node.v_mut())
            .a1;
    cur_trees = rest.get();
  }
  auto _value = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
  (_write ? *(*_write = std::make_shared<
                  MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>>>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t MemSafetyProbe::apply_all(
    const MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>> &fns,
    uint64_t x) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>> *fns;
  };

  struct _after_apply_all {
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_apply_all>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&fns});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>> &fns =
          *std::get<_call>(_popped).fns;
      _stack.pop_back();
      if (std::holds_alternative<
              MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
              fns.v())) {
        _result = 0;
      } else {
        const auto &[f, rest] = std::get<
            MemSafetyProbe::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            fns.v());
        _stack.emplace_back(_after_apply_all{f});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_apply_all>(_popped));
      _stack.pop_back();
      _result = f(x) + _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe::fold_compose(
    const MemSafetyProbe::mylist<MemSafetyProbe::tree> &trees,
    const crane::fn<uint64_t(uint64_t)> &acc, uint64_t x) {
  crane::fn<uint64_t(uint64_t)> cur_acc = acc;
  const MemSafetyProbe::mylist<MemSafetyProbe::tree> *cur_trees = &trees;
  while (const auto *m =
             std::get_if<MemSafetyProbe::mylist<MemSafetyProbe::tree>::Mycons>(
                 &cur_trees->v())) {
    const auto &[t, rest] = *m;
    cur_acc = [=, t = t](uint64_t n) { return cur_acc(t.sum_values(n)); };
    cur_trees = rest.get();
  }
  return cur_acc(x);
}

uint64_t MemSafetyProbe::match_partial(MemSafetyProbe::tree t) {
  crane::fn<uint64_t(uint64_t)> f =
      [=](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
  if (std::holds_alternative<MemSafetyProbe::tree::Leaf>(t.v())) {
    return f(UINT64_C(0));
  }
  const auto &[_, v, _] = std::get<MemSafetyProbe::tree::Node>(t.v());
  return f(std::move(v));
}

uint64_t MemSafetyProbe::add3(uint64_t a, uint64_t b, uint64_t c) {
  return a + b + c;
}

MemSafetyProbe::fn_box MemSafetyProbe::make_box(MemSafetyProbe::tree t) {
  return fn_box::box([=, t = std::move(t)](uint64_t _x0) -> uint64_t {
    return t.sum_values(_x0);
  });
}

MemSafetyProbe::fn_box
MemSafetyProbe::box_from_match(const MemSafetyProbe::tree &t) {
  if (std::holds_alternative<MemSafetyProbe::tree::Leaf>(t.v())) {
    return fn_box::box([](uint64_t n) { return n; });
  }
  const auto &[l, _, _] = std::get<MemSafetyProbe::tree::Node>(t.v());
  const MemSafetyProbe::tree &l_value = *l;
  return fn_box::box([=, l_value = l_value](uint64_t _x0) -> uint64_t {
    return l_value.sum_values(_x0);
  });
}
