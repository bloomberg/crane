#include "loopify_mutual_folds_both_ways.h"

uint64_t
LoopifyMutualFoldsBothWays::h(uint64_t k,
                              const LoopifyMutualFoldsBothWays::a &t0) {
  auto oa0_impl = [=](auto &_self_oa0, auto &_self_ob0,
                      LoopifyMutualFoldsBothWays::a t) -> uint64_t {
    if (std::holds_alternative<LoopifyMutualFoldsBothWays::a::A0>(t.v())) {
      const auto &[l] = std::get<LoopifyMutualFoldsBothWays::a::A0>(t.v());
      return k + l->template fold_left<uint64_t>(
                     [=](uint64_t s, const LoopifyMutualFoldsBothWays::b &y) {
                       return s * 3 + _self_ob0(_self_oa0, _self_ob0, y);
                     },
                     UINT64_C(1));
    } else if (std::holds_alternative<LoopifyMutualFoldsBothWays::a::A1>(t.v())) {
      const auto &[l] = std::get<LoopifyMutualFoldsBothWays::a::A1>(t.v());
      return l->template fold_left<uint64_t>(
          [=](uint64_t s, const LoopifyMutualFoldsBothWays::a &x) {
            return s * 3 + _self_oa0(_self_oa0, _self_ob0, x);
          },
          UINT64_C(1));
    } else {
      const auto &[o] = std::get<LoopifyMutualFoldsBothWays::a::A2>(t.v());
      if ((*o).has_value()) {
        const LoopifyMutualFoldsBothWays::b &y = **o;
        return _self_ob0(_self_oa0, _self_ob0, y) + 1;
      }
      return k;
    }
  };
  auto ob0_impl = [](auto &_self_oa0, auto &_self_ob0,
                     LoopifyMutualFoldsBothWays::b t) -> uint64_t {
    if (std::holds_alternative<LoopifyMutualFoldsBothWays::b::B1>(t.v())) {
      const auto &[l] = std::get<LoopifyMutualFoldsBothWays::b::B1>(t.v());
      return _self_oa0(_self_oa0, _self_ob0, *l) + 1;
    } else {
      const auto &[y, l, m] =
          std::get<LoopifyMutualFoldsBothWays::b::B2>(t.v());
      return _self_ob0(_self_oa0, _self_ob0, *y) +
             l->template fold_left<uint64_t>(
                 [=](uint64_t s, const LoopifyMutualFoldsBothWays::a &x) {
                   return s * 3 + _self_oa0(_self_oa0, _self_ob0, x);
                 },
                 UINT64_C(1)) +
             m->template fold_left<uint64_t>(
                 [=](uint64_t s, const LoopifyMutualFoldsBothWays::b &y0) {
                   return s * 2 + _self_ob0(_self_oa0, _self_ob0, y0);
                 },
                 UINT64_C(1));
    }
  };
  auto oa0 = [=](LoopifyMutualFoldsBothWays::a t) -> uint64_t {
    return oa0_impl(oa0_impl, ob0_impl, std::move(t));
  };
  auto ob0 = [=, oa0_impl = std::move(oa0_impl),
              ob0_impl = std::move(ob0_impl)](LoopifyMutualFoldsBothWays::b t)
      -> uint64_t { return ob0_impl(oa0_impl, ob0_impl, std::move(t)); };
  return oa0(t0);
}

uint64_t
LoopifyMutualFoldsBothWays::oa(const LoopifyMutualFoldsBothWays::a &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    LoopifyMutualFoldsBothWays::a t;
  };

  struct _call_fold_left0 {
    uint64_t a0;
    List<LoopifyMutualFoldsBothWays::a> l0;
  };

  struct _after_oa {};

  struct _after_first_oa {
    uint64_t a0;
    std::shared_ptr<List<LoopifyMutualFoldsBothWays::a>> l1;
  };

  using _frame =
      std::variant<_call, _call_fold_left0, _after_oa, _after_first_oa>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualFoldsBothWays::a::A0>(t.v())) {
        const auto &[l] = std::get<LoopifyMutualFoldsBothWays::a::A0>(t.v());
        uint64_t _tmp2;
        auto fold_left0 = [&](const List<LoopifyMutualFoldsBothWays::b> &l0,
                              uint64_t a0) -> uint64_t {
          const List<LoopifyMutualFoldsBothWays::b> *cur_l0 = &l0;
          while (const auto *c =
                     std::get_if<List<LoopifyMutualFoldsBothWays::b>::Cons>(
                         &cur_l0->v())) {
            const auto &[b0, l1] = *c;
            a0 = a0 * 3 + ob(b0);
            cur_l0 = l1.get();
          }
          return a0;
        };
        _tmp2 = fold_left0(*l, UINT64_C(1));
        _result = 6 + _tmp2;
      } else if (
              std::holds_alternative<LoopifyMutualFoldsBothWays::a::A1>(t.v())) {
        const auto &[l] = std::get<LoopifyMutualFoldsBothWays::a::A1>(t.v());
        _stack.emplace_back(_call_fold_left0{UINT64_C(1), *l});
      } else {
        const auto &[o] = std::get<LoopifyMutualFoldsBothWays::a::A2>(t.v());
        if ((*o).has_value()) {
          const LoopifyMutualFoldsBothWays::b &y = **o;
          if (std::holds_alternative<LoopifyMutualFoldsBothWays::b::B1>(y.v())) {
            const auto &[l] =
                std::get<LoopifyMutualFoldsBothWays::b::B1>(y.v());
            _stack.emplace_back(_after_oa{});
            _stack.emplace_back(_call{*l});
          } else {
            const auto &[y0, l, m] =
                std::get<LoopifyMutualFoldsBothWays::b::B2>(y.v());
            uint64_t _tmp9 = ob(*y0);
            uint64_t _tmp8;
            auto fold_left0 = [&](const List<LoopifyMutualFoldsBothWays::a> &l0,
                                  uint64_t a0) -> uint64_t {
              const List<LoopifyMutualFoldsBothWays::a> *cur_l0 = &l0;
              while (const auto *c =
                         std::get_if<List<LoopifyMutualFoldsBothWays::a>::Cons>(
                             &cur_l0->v())) {
                const auto &[b0, l1] = *c;
                a0 = a0 * 3 + oa(b0);
                cur_l0 = l1.get();
              }
              return a0;
            };
            _tmp8 = fold_left0(*l, UINT64_C(1));
            uint64_t _tmp7;
            auto fold_left1 = [&](const List<LoopifyMutualFoldsBothWays::b> &l0,
                                  uint64_t a0) -> uint64_t {
              const List<LoopifyMutualFoldsBothWays::b> *cur_l0 = &l0;
              while (const auto *c =
                         std::get_if<List<LoopifyMutualFoldsBothWays::b>::Cons>(
                             &cur_l0->v())) {
                const auto &[b0, l1] = *c;
                a0 = a0 * 2 + ob(b0);
                cur_l0 = l1.get();
              }
              return a0;
            };
            _tmp7 = fold_left1(*m, UINT64_C(1));
            _result = _tmp9 + _tmp8 + _tmp7 + 1;
          }
        } else {
          _result = 6;
        }
      }
    } else if (std::holds_alternative<_call_fold_left0>(_popped)) {
      auto [a0, l0] = std::move(std::get<_call_fold_left0>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyMutualFoldsBothWays::a>::Nil>(
              l0.v())) {
        _result = a0;
      } else {
        const auto &[b0, l1] =
            std::get<List<LoopifyMutualFoldsBothWays::a>::Cons>(l0.v());
        _stack.emplace_back(_after_first_oa{a0, l1});
        _stack.emplace_back(_call{b0});
      }
    } else if (std::holds_alternative<_after_oa>(_popped)) {
      _stack.pop_back();
      _result = _result + 1 + 1;
    } else {
      auto [a0, l1] = std::move(std::get<_after_first_oa>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_fold_left0{a0 * UINT64_C(3) + _result, *l1});
    }
  }
  return _result;
}

uint64_t
LoopifyMutualFoldsBothWays::ob(const LoopifyMutualFoldsBothWays::b &t) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    LoopifyMutualFoldsBothWays::b t;
  };

  struct _call_fold_left0 {
    uint64_t a0;
    List<LoopifyMutualFoldsBothWays::b> l1;
  };

  struct _after_fold_left0 {};

  struct _after_ob {};

  struct _after_ob_in_B2 {
    std::shared_ptr<List<LoopifyMutualFoldsBothWays::a>> l;
    std::shared_ptr<List<LoopifyMutualFoldsBothWays::b>> m;
  };

  struct _after_first_ob {
    uint64_t a0;
    std::shared_ptr<List<LoopifyMutualFoldsBothWays::b>> l2;
  };

  using _frame = std::variant<_call, _call_fold_left0, _after_fold_left0,
                              _after_ob, _after_ob_in_B2, _after_first_ob>;
  uint64_t _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{t});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [t] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualFoldsBothWays::b::B1>(t.v())) {
        const auto &[l] = std::get<LoopifyMutualFoldsBothWays::b::B1>(t.v());
        if (std::holds_alternative<LoopifyMutualFoldsBothWays::a::A0>(l->v())) {
          const auto &[l0] =
              std::get<LoopifyMutualFoldsBothWays::a::A0>(l->v());
          _stack.emplace_back(_after_fold_left0{});
          _stack.emplace_back(_call_fold_left0{UINT64_C(1), *l0});
        } else if (std::holds_alternative<LoopifyMutualFoldsBothWays::a::A1>(
                       l->v())) {
          const auto &[l0] =
              std::get<LoopifyMutualFoldsBothWays::a::A1>(l->v());
          uint64_t _tmp6;
          auto fold_left0 = [&](const List<LoopifyMutualFoldsBothWays::a> &l1,
                                uint64_t a0) -> uint64_t {
            const List<LoopifyMutualFoldsBothWays::a> *cur_l1 = &l1;
            while (const auto *c =
                       std::get_if<List<LoopifyMutualFoldsBothWays::a>::Cons>(
                           &cur_l1->v())) {
              const auto &[b0, l2] = *c;
              a0 = a0 * 3 + oa(b0);
              cur_l1 = l2.get();
            }
            return a0;
          };
          _tmp6 = fold_left0(*l0, UINT64_C(1));
          _result = _tmp6 + 1;
        } else {
          const auto &[o] = std::get<LoopifyMutualFoldsBothWays::a::A2>(l->v());
          uint64_t _tmp7;
          if ((*o).has_value()) {
            const LoopifyMutualFoldsBothWays::b &y = **o;
            _stack.emplace_back(_after_ob{});
            _stack.emplace_back(_call{y});
          } else {
            _tmp7 = 6;
            _result = _tmp7 + 1;
          }
        }
      } else {
        const auto &[y, l, m] =
            std::get<LoopifyMutualFoldsBothWays::b::B2>(t.v());
        _stack.emplace_back(_after_ob_in_B2{l, m});
        _stack.emplace_back(_call{*y});
      }
    } else if (std::holds_alternative<_call_fold_left0>(_popped)) {
      auto [a0, l1] = std::move(std::get<_call_fold_left0>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<LoopifyMutualFoldsBothWays::b>::Nil>(
              l1.v())) {
        _result = a0;
      } else {
        const auto &[b0, l2] =
            std::get<List<LoopifyMutualFoldsBothWays::b>::Cons>(l1.v());
        _stack.emplace_back(_after_first_ob{a0, l2});
        _stack.emplace_back(_call{b0});
      }
    } else if (std::holds_alternative<_after_fold_left0>(_popped)) {
      _stack.pop_back();
      _result = 6 + _result + 1;
    } else if (std::holds_alternative<_after_ob>(_popped)) {
      _stack.pop_back();
      _result = _result + 1 + 1;
    } else if (std::holds_alternative<_after_ob_in_B2>(_popped)) {
      auto [l, m] = std::move(std::get<_after_ob_in_B2>(_popped));
      _stack.pop_back();
      uint64_t _tmp11;
      auto fold_left0 = [&](const List<LoopifyMutualFoldsBothWays::a> &l0,
                            uint64_t a0) -> uint64_t {
        const List<LoopifyMutualFoldsBothWays::a> *cur_l0 = &l0;
        while (const auto *c =
                   std::get_if<List<LoopifyMutualFoldsBothWays::a>::Cons>(
                       &cur_l0->v())) {
          const auto &[b0, l1] = *c;
          a0 = a0 * 3 + oa(b0);
          cur_l0 = l1.get();
        }
        return a0;
      };
      _tmp11 = fold_left0(*l, UINT64_C(1));
      uint64_t _tmp10;
      auto fold_left1 = [&](const List<LoopifyMutualFoldsBothWays::b> &l0,
                            uint64_t a0) -> uint64_t {
        const List<LoopifyMutualFoldsBothWays::b> *cur_l0 = &l0;
        while (const auto *c =
                   std::get_if<List<LoopifyMutualFoldsBothWays::b>::Cons>(
                       &cur_l0->v())) {
          const auto &[b0, l1] = *c;
          a0 = a0 * 2 + ob(b0);
          cur_l0 = l1.get();
        }
        return a0;
      };
      _tmp10 = fold_left1(*m, UINT64_C(1));
      _result = _result + _tmp11 + _tmp10;
    } else {
      auto [a0, l2] = std::move(std::get<_after_first_ob>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_fold_left0{a0 * UINT64_C(3) + _result, *l2});
    }
  }
  return _result;
}
