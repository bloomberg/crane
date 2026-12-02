#include "mem_safety_probe10.h"

uint64_t MemSafetyProbe10::sum_fns(
    const MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>> &l) {
  // Explicit stack for the non-tail recursion of sum_fns.
  struct _call {
    const MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>> *l;
  };

  struct _after_sum_fns {
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_sum_fns>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>> &l = *l_ptr;
      if (std::holds_alternative<
              MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[f, rest] = std::get<
            MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            l.v());
        _stack.emplace_back(_after_sum_fns{f});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_sum_fns>(_popped));
      _stack.pop_back();
      _result = f(UINT64_C(0)) + _result;
    }
  }
  return _result;
}

uint64_t
MemSafetyProbe10::chain_adders(const MemSafetyProbe10::mylist<uint64_t> &l,
                               const crane::fn<uint64_t(uint64_t)> &acc,
                               uint64_t x) {
  // Tail recursion as a loop.
  crane::fn<uint64_t(uint64_t)> cur_acc = acc;
  const MemSafetyProbe10::mylist<uint64_t> *cur_l = &l;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe10::mylist<uint64_t>::Mynil>(
            cur_l->v())) {
      return cur_acc(x);
    } else {
      const auto &[h, t] =
          std::get<MemSafetyProbe10::mylist<uint64_t>::Mycons>(cur_l->v());
      const MemSafetyProbe10::mylist<uint64_t> &t_value = *t;
      cur_acc = [=](uint64_t n) { return cur_acc(h + n); };
      cur_l = &t_value;
    }
  }
}

MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe10::collect_adders(const MemSafetyProbe10::tree &t) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>> _root{};
  std::shared_ptr<MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>> *_write =
      nullptr;
  const MemSafetyProbe10::tree *cur_t = &t;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe10::tree::Leaf>(cur_t->v())) {
      auto _value = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
      (_write ? *(*_write = std::make_shared<
                      MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[l, v, r] =
          std::get<MemSafetyProbe10::tree::Node>(cur_t->v());
      const MemSafetyProbe10::tree &l_value = *l;
      const MemSafetyProbe10::tree &r_value = *r;
      auto _cell1 = std::make_shared<
          MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>>(
          MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
              [=, l_value = l_value](uint64_t n) {
                return l_value.tree_sum() + n;
              },
              nullptr));
      auto _cell2 = std::make_shared<
          MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>>(
          MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
              [=, r_value = r_value](uint64_t n) {
                return r_value.tree_sum() + n;
              },
              nullptr));
      std::get<MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
          _cell1->v_mut())
          .a1 = std::move(_cell2);
      auto _cell =
          MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
              [=](uint64_t n) { return v + n; },
              std::move(_cell1));
      MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>> &_node =
          _write ? *(*_write = std::make_shared<MemSafetyProbe10::mylist<
                         crane::fn<uint64_t(uint64_t)>>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write =
          &std::get<
              MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
              std::get<
                  MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
                  std::get<MemSafetyProbe10::mylist<
                      crane::fn<uint64_t(uint64_t)>>::Mycons>(_node.v_mut()).a1->v_mut())
                  .a1->v_mut())
              .a1;
      cur_t = &l_value;
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t MemSafetyProbe10::choose_fn(std::optional<bool> o, uint64_t v,
                                     uint64_t n) {
  if (o.has_value()) {
    const bool &b = *o;
    if (b) {
      return v + n;
    }
    return v * n;
  }
  return n;
}

std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
MemSafetyProbe10::pair_with_fn(uint64_t n) {
  return std::make_pair(
      crane::fn<uint64_t(uint64_t)>([=](uint64_t x) { return n + x; }),
      n * 2);
}

MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe10::build_tree_fns(const MemSafetyProbe10::tree &t,
                                 uint64_t depth) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>> _root{};
  std::shared_ptr<MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>> *_write =
      nullptr;
  const MemSafetyProbe10::tree *cur_t = &t;
  while (true) {
    if (depth == 0) {
      auto _value = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
      (_write ? *(*_write = std::make_shared<
                      MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    }
    uint64_t d = depth - 1;
    if (std::holds_alternative<MemSafetyProbe10::tree::Leaf>(cur_t->v())) {
      auto _value = mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
          [](uint64_t n) { return n; },
          mylist<crane::fn<uint64_t(uint64_t)>>::mynil());
      (_write ? *(*_write = std::make_shared<
                      MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[l, v, r] =
          std::get<MemSafetyProbe10::tree::Node>(cur_t->v());
      const MemSafetyProbe10::tree &l_value = *l;
      const MemSafetyProbe10::tree &r_value = *r;
      auto _cell =
          MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
              [=](uint64_t n) { return v + n; },
              std::make_shared<
                  MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>>(
                  MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
                      [=, l_value = l_value, r_value = r_value](uint64_t n) {
                        return l_value.tree_sum() + r_value.tree_sum() + n;
                      },
                      nullptr)));
      MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>> &_node =
          _write ? *(*_write = std::make_shared<MemSafetyProbe10::mylist<
                         crane::fn<uint64_t(uint64_t)>>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write =
          &std::get<
              MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
              std::get<
                  MemSafetyProbe10::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
                  _node.v_mut())
                  .a1->v_mut())
              .a1;
      depth = d;
      cur_t = &l_value;
      continue;
    }
  }
  return std::move(*_root);
}
