#include "mem_safety_probe16.h"

uint64_t
MemSafetyProbe16::sum_list(const MemSafetyProbe16::mylist<uint64_t> &l) {
  // Explicit stack for the non-tail recursion of sum_list.
  struct _call {
    const MemSafetyProbe16::mylist<uint64_t> *l;
  };

  struct _after_sum_list {
    uint64_t x;
  };

  using _frame = std::variant<_call, _after_sum_list>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&l});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [l_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe16::mylist<uint64_t> &l = *l_ptr;
      if (std::holds_alternative<MemSafetyProbe16::mylist<uint64_t>::Mynil>(
              l.v())) {
        _result = 0;
      } else {
        const auto &[x, xs] =
            std::get<MemSafetyProbe16::mylist<uint64_t>::Mycons>(l.v());
        _stack.emplace_back(_after_sum_list{x});
        _stack.emplace_back(_call{xs.get()});
      }
    } else {
      auto [x] = std::move(std::get<_after_sum_list>(_popped));
      _stack.pop_back();
      _result = x + _result;
    }
  }
  return _result;
}

MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe16::build_summers(
    const MemSafetyProbe16::mylist<MemSafetyProbe16::tree> &trees) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>> _root{};
  std::shared_ptr<MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>> *_write =
      nullptr;
  const MemSafetyProbe16::mylist<MemSafetyProbe16::tree> *cur_trees = &trees;
  while (true) {
    if (std::holds_alternative<
            MemSafetyProbe16::mylist<MemSafetyProbe16::tree>::Mynil>(
            cur_trees->v())) {
      auto _value = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
      (_write ? *(*_write = std::make_shared<
                      MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>>(
                      std::move(_value)))
              : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[t, rest] =
          std::get<MemSafetyProbe16::mylist<MemSafetyProbe16::tree>::Mycons>(
              cur_trees->v());
      const MemSafetyProbe16::mylist<MemSafetyProbe16::tree> &rest_value =
          *rest;
      auto _cell =
          MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
              [=, t = t](uint64_t _x0) -> uint64_t {
                return t.make_summer(_x0);
              },
              nullptr);
      MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>> &_node =
          _write ? *(*_write = std::make_shared<MemSafetyProbe16::mylist<
                         crane::fn<uint64_t(uint64_t)>>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write =
          &std::get<
              MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
              _node.v_mut())
              .a1;
      cur_trees = &rest_value;
      continue;
    }
  }
  return std::move(*_root);
}

uint64_t MemSafetyProbe16::apply_fns(
    const MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>> &fns,
    uint64_t x) {
  // Explicit stack for the non-tail recursion of apply_fns.
  struct _call {
    const MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>> *fns;
  };

  struct _after_apply_fns {
    crane::fn<uint64_t(uint64_t)> f;
  };

  using _frame = std::variant<_call, _after_apply_fns>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&fns});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [fns_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>> &fns =
          *fns_ptr;
      if (std::holds_alternative<
              MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
              fns.v())) {
        _result = 0;
      } else {
        const auto &[f, rest] = std::get<
            MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            fns.v());
        _stack.emplace_back(_after_apply_fns{f});
        _stack.emplace_back(_call{rest.get()});
      }
    } else {
      auto [f] = std::move(std::get<_after_apply_fns>(_popped));
      _stack.pop_back();
      _result = f(x) + _result;
    }
  }
  return _result;
}

uint64_t MemSafetyProbe16::compose_summers(
    const MemSafetyProbe16::mylist<MemSafetyProbe16::tree> &trees,
    const crane::fn<uint64_t(uint64_t)> &acc, uint64_t x) {
  // Tail recursion as a loop.
  crane::fn<uint64_t(uint64_t)> cur_acc = acc;
  const MemSafetyProbe16::mylist<MemSafetyProbe16::tree> *cur_trees = &trees;
  while (true) {
    if (std::holds_alternative<
            MemSafetyProbe16::mylist<MemSafetyProbe16::tree>::Mynil>(
            cur_trees->v())) {
      return cur_acc(x);
    } else {
      const auto &[t, rest] =
          std::get<MemSafetyProbe16::mylist<MemSafetyProbe16::tree>::Mycons>(
              cur_trees->v());
      const MemSafetyProbe16::mylist<MemSafetyProbe16::tree> &rest_value =
          *rest;
      cur_acc = [=, t = t](uint64_t n) { return cur_acc(t.tree_sum() + n); };
      cur_trees = &rest_value;
    }
  }
}

MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>
MemSafetyProbe16::multi_capture_tree(MemSafetyProbe16::tree t, uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>> _root{};
  std::shared_ptr<MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>> *_write =
      nullptr;
  while (n != 0) {
    auto _cell =
        MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons(
            [=](uint64_t x) { return t.tree_sum() + x + n; },
            nullptr);
    MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>> &_node =
        _write ? *(*_write = std::make_shared<
                       MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>>(
                       std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write =
        &std::get<
            MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
            _node.v_mut())
            .a1;
    --n;
    continue;
  }
  auto _value = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
  (_write ? *(*_write = std::make_shared<
                  MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>>(
                  std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}

uint64_t MemSafetyProbe16::nested_match_closure(
    const MemSafetyProbe16::tree &t,
    const MemSafetyProbe16::mylist<uint64_t> &l, uint64_t n) {
  if (std::holds_alternative<MemSafetyProbe16::tree::Leaf>(t.v())) {
    return n;
  } else {
    const auto &[lt, v, rt] = std::get<MemSafetyProbe16::tree::Node>(t.v());
    if (std::holds_alternative<MemSafetyProbe16::mylist<uint64_t>::Mynil>(l.v())) {
      return v + n;
    } else {
      const auto &[x, _] =
          std::get<MemSafetyProbe16::mylist<uint64_t>::Mycons>(l.v());
      return lt->tree_sum() + rt->tree_sum() + v + x + n;
    }
  }
}

MemSafetyProbe16::mylist<uint64_t> MemSafetyProbe16::zip_apply(
    const MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>> &fns,
    const MemSafetyProbe16::mylist<uint64_t> &vals) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<MemSafetyProbe16::mylist<uint64_t>> _root{};
  std::shared_ptr<MemSafetyProbe16::mylist<uint64_t>> *_write = nullptr;
  const MemSafetyProbe16::mylist<uint64_t> *cur_vals = &vals;
  const MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>> *cur_fns = &fns;
  while (true) {
    if (std::holds_alternative<
            MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>::Mynil>(
            cur_fns->v())) {
      auto _value = mylist<uint64_t>::mynil();
      (
          _write ? *(*_write =
                         std::make_shared<MemSafetyProbe16::mylist<uint64_t>>(
                             std::move(_value)))
                 : _root.emplace(std::move(_value)));
      break;
    } else {
      const auto &[f, rest_fns] = std::get<
          MemSafetyProbe16::mylist<crane::fn<uint64_t(uint64_t)>>::Mycons>(
          cur_fns->v());
      if (std::holds_alternative<MemSafetyProbe16::mylist<uint64_t>::Mynil>(
              cur_vals->v())) {
        auto _value = mylist<uint64_t>::mynil();
        (_write ? *(*_write =
                        std::make_shared<MemSafetyProbe16::mylist<uint64_t>>(
                            std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[v, rest_vals] =
            std::get<MemSafetyProbe16::mylist<uint64_t>::Mycons>(cur_vals->v());
        auto _cell = MemSafetyProbe16::mylist<uint64_t>::Mycons(f(v), nullptr);
        MemSafetyProbe16::mylist<uint64_t> &_node = _write
            ? *(*_write = std::make_shared<MemSafetyProbe16::mylist<uint64_t>>(
                    std::move(_cell)))
            : _root.emplace(std::move(_cell));
        _write =
            &std::get<MemSafetyProbe16::mylist<uint64_t>::Mycons>(_node.v_mut()).a1;
        cur_vals = rest_vals.get();
        cur_fns = rest_fns.get();
        continue;
      }
    }
  }
  return std::move(*_root);
}

MemSafetyProbe16::mylist<uint64_t> MemSafetyProbe16::flatten_cps_aux(
    const MemSafetyProbe16::tree &t, const crane::fn<MemSafetyProbe16::mylist<
                                         uint64_t>(
                                         MemSafetyProbe16::mylist<uint64_t>)> &k) {
  // Tail recursion as a loop.
  crane::fn<
      MemSafetyProbe16::mylist<uint64_t>(MemSafetyProbe16::mylist<uint64_t>)> cur_k =
      k;
  const MemSafetyProbe16::tree *cur_t = &t;
  while (true) {
    if (std::holds_alternative<MemSafetyProbe16::tree::Leaf>(cur_t->v())) {
      return cur_k(mylist<uint64_t>::mynil());
    } else {
      const auto &[l, v, r] =
          std::get<MemSafetyProbe16::tree::Node>(cur_t->v());
      const MemSafetyProbe16::tree &l_value = *l;
      const MemSafetyProbe16::tree &r_value = *r;
      cur_k =
          [=, r_value = r_value](const MemSafetyProbe16::mylist<uint64_t> &ll) {
            return flatten_cps_aux(
                r_value,
                [=, cur_k = cur_k, ll = ll](
                    const MemSafetyProbe16::mylist<uint64_t> &rl) {
                  return cur_k(ll.myapp(mylist<uint64_t>::mycons(v, rl)));
                });
          };
      cur_t = &l_value;
    }
  }
}

MemSafetyProbe16::mylist<uint64_t>
MemSafetyProbe16::flatten_cps(const MemSafetyProbe16::tree &t) {
  return flatten_cps_aux(t,
                         [](MemSafetyProbe16::mylist<uint64_t> x) {
                           return x;
                         });
}
