#include "loopify_mutual_bind.h"

std::optional<uint64_t>
LoopifyMutualBind::ev(const LoopifyMutualBind::expr &e) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMutualBind::expr *e;
  };

  struct _after_first_ev {
    const LoopifyMutualBind::expr *b;
  };

  struct _after_second_ev {
    uint64_t a0;
  };

  struct _after_first_ev_in_Add {
    const LoopifyMutualBind::expr *a;
    const LoopifyMutualBind::expr *b;
    std::shared_ptr<LoopifyMutualBind::expr> b0;
  };

  using _frame = std::variant<_call, _after_first_ev, _after_second_ev,
                              _after_first_ev_in_Add>;
  std::optional<uint64_t> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&e});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMutualBind::expr &e = *std::get<_call>(_popped).e;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualBind::expr::Lit>(e.v())) {
        const auto &[n] = std::get<LoopifyMutualBind::expr::Lit>(e.v());
        _result = std::make_optional<uint64_t>(n);
      } else if (std::holds_alternative<LoopifyMutualBind::expr::Add>(e.v())) {
        const auto &[a, b] = std::get<LoopifyMutualBind::expr::Add>(e.v());
        _stack.emplace_back(_after_first_ev{b.get()});
        _stack.emplace_back(_call{a.get()});
      } else if (std::holds_alternative<LoopifyMutualBind::expr::If>(e.v())) {
        const auto &[c, a, b] = std::get<LoopifyMutualBind::expr::If>(e.v());
        if (std::holds_alternative<LoopifyMutualBind::expr::Lit>(c->v())) {
          const auto &[n] = std::get<LoopifyMutualBind::expr::Lit>(c->v());
          std::optional<bool> _tmp5 = std::make_optional<bool>(n == 0);
          if (_tmp5.has_value()) {
            const bool &a0 = *_tmp5;
            if (a0) {
              _stack.emplace_back(_call{a.get()});
            } else {
              _stack.emplace_back(_call{b.get()});
            }
          } else {
            _result = std::optional<uint64_t>();
          }
        } else if (std::holds_alternative<LoopifyMutualBind::expr::Add>(c->v())) {
          const auto &[a0, b0] = std::get<LoopifyMutualBind::expr::Add>(c->v());
          _stack.emplace_back(_after_first_ev_in_Add{a.get(), b.get(), b0});
          _stack.emplace_back(_call{a0.get()});
        } else {
          std::optional<bool> _tmp7 = std::make_optional<bool>(false);
          if (_tmp7.has_value()) {
            const bool &a0 = *_tmp7;
            if (a0) {
              _stack.emplace_back(_call{a.get()});
            } else {
              _stack.emplace_back(_call{b.get()});
            }
          } else {
            _result = std::optional<uint64_t>();
          }
        }
      } else {
        _result = std::optional<uint64_t>();
      }
    } else if (std::holds_alternative<_after_first_ev>(_popped)) {
      const LoopifyMutualBind::expr &b = *std::get<_after_first_ev>(_popped).b;
      _stack.pop_back();
      std::optional<uint64_t> _tmp2 = std::move(_result);
      if (_tmp2.has_value()) {
        const uint64_t &a0 = *_tmp2;
        _stack.emplace_back(_after_second_ev{a0});
        _stack.emplace_back(_call{&b});
      } else {
        _result = std::optional<uint64_t>();
      }
    } else if (std::holds_alternative<_after_second_ev>(_popped)) {
      auto [a0] = std::move(std::get<_after_second_ev>(_popped));
      _stack.pop_back();
      _result = bind<uint64_t, uint64_t>(_result, [=](uint64_t y) {
        return std::make_optional<uint64_t>(a0 + y);
      });
    } else {
      const LoopifyMutualBind::expr &a =
          *std::get<_after_first_ev_in_Add>(_popped).a;
      const LoopifyMutualBind::expr &b =
          *std::get<_after_first_ev_in_Add>(_popped).b;
      auto [_, _, b0] = std::move(std::get<_after_first_ev_in_Add>(_popped));
      _stack.pop_back();
      std::optional<uint64_t> _tmp4 = std::move(_result);
      std::optional<bool> _tmp6;
      if (_tmp4.has_value()) {
        const uint64_t &a1 = *_tmp4;
        _tmp6 = bind<bool, bool>(test(*b0), [=](bool t) {
          return std::make_optional<bool>(t && a1 == UINT64_C(0));
        });
      } else {
        _tmp6 = std::optional<bool>();
      }
      if (_tmp6.has_value()) {
        const bool &a1 = *_tmp6;
        if (a1) {
          _stack.emplace_back(_call{&a});
        } else {
          _stack.emplace_back(_call{&b});
        }
      } else {
        _result = std::optional<uint64_t>();
      }
    }
  }
  return _result;
}

std::optional<bool> LoopifyMutualBind::test(const LoopifyMutualBind::expr &e) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const LoopifyMutualBind::expr *e;
  };

  struct _after_test {
    uint64_t a0;
  };

  struct _after_test_in_Some {
    uint64_t a1;
  };

  struct _after_first_test {
    const LoopifyMutualBind::expr *b;
    std::shared_ptr<LoopifyMutualBind::expr> a0;
    std::shared_ptr<LoopifyMutualBind::expr> b0;
  };

  struct _after_second_test {
    uint64_t a1;
  };

  struct _after_test_in_Some_2 {
    uint64_t a0;
  };

  using _frame =
      std::variant<_call, _after_test, _after_test_in_Some, _after_first_test,
                   _after_second_test, _after_test_in_Some_2>;
  std::optional<bool> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&e});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const LoopifyMutualBind::expr &e = *std::get<_call>(_popped).e;
      _stack.pop_back();
      if (std::holds_alternative<LoopifyMutualBind::expr::Lit>(e.v())) {
        const auto &[n] = std::get<LoopifyMutualBind::expr::Lit>(e.v());
        _result = std::make_optional<bool>(n == 0);
      } else if (std::holds_alternative<LoopifyMutualBind::expr::Add>(e.v())) {
        const auto &[a, b] = std::get<LoopifyMutualBind::expr::Add>(e.v());
        if (std::holds_alternative<LoopifyMutualBind::expr::Lit>(a->v())) {
          const auto &[n] = std::get<LoopifyMutualBind::expr::Lit>(a->v());
          std::optional<uint64_t> _tmp5 = std::make_optional<uint64_t>(n);
          if (_tmp5.has_value()) {
            const uint64_t &a0 = *_tmp5;
            _stack.emplace_back(_after_test{a0});
            _stack.emplace_back(_call{b.get()});
          } else {
            _result = std::optional<bool>();
          }
        } else if (std::holds_alternative<LoopifyMutualBind::expr::Add>(a->v())) {
          const auto &[a0, b0] = std::get<LoopifyMutualBind::expr::Add>(a->v());
          std::optional<uint64_t> _tmp2 = ev(*a0);
          std::optional<uint64_t> _tmp7;
          if (_tmp2.has_value()) {
            const uint64_t &a1 = *_tmp2;
            _tmp7 = bind<uint64_t, uint64_t>(ev(*b0), [=](uint64_t y) {
              return std::make_optional<uint64_t>(a1 + y);
            });
          } else {
            _tmp7 = std::optional<uint64_t>();
          }
          if (_tmp7.has_value()) {
            const uint64_t &a1 = *_tmp7;
            _stack.emplace_back(_after_test_in_Some{a1});
            _stack.emplace_back(_call{b.get()});
          } else {
            _result = std::optional<bool>();
          }
        } else if (std::holds_alternative<LoopifyMutualBind::expr::If>(a->v())) {
          const auto &[c, a0, b0] =
              std::get<LoopifyMutualBind::expr::If>(a->v());
          _stack.emplace_back(_after_first_test{b.get(), a0, b0});
          _stack.emplace_back(_call{c.get()});
        } else {
          std::optional<uint64_t> _tmp11 = std::optional<uint64_t>();
          if (_tmp11.has_value()) {
            const uint64_t &a0 = *_tmp11;
            _stack.emplace_back(_after_test_in_Some_2{a0});
            _stack.emplace_back(_call{b.get()});
          } else {
            _result = std::optional<bool>();
          }
        }
      } else {
        _result = std::make_optional<bool>(false);
      }
    } else if (std::holds_alternative<_after_test>(_popped)) {
      auto [a0] = std::move(std::get<_after_test>(_popped));
      _stack.pop_back();
      _result = bind<bool, bool>(_result, [=](bool t) {
        return std::make_optional<bool>(t && a0 == UINT64_C(0));
      });
    } else if (std::holds_alternative<_after_test_in_Some>(_popped)) {
      auto [a1] = std::move(std::get<_after_test_in_Some>(_popped));
      _stack.pop_back();
      _result = bind<bool, bool>(_result, [=](bool t) {
        return std::make_optional<bool>(t && a1 == UINT64_C(0));
      });
    } else if (std::holds_alternative<_after_first_test>(_popped)) {
      const LoopifyMutualBind::expr &b =
          *std::get<_after_first_test>(_popped).b;
      auto [_, a0, b0] = std::move(std::get<_after_first_test>(_popped));
      _stack.pop_back();
      std::optional<bool> _tmp3 = std::move(_result);
      std::optional<uint64_t> _tmp9;
      if (_tmp3.has_value()) {
        const bool &a1 = *_tmp3;
        if (a1) {
          _tmp9 = ev(*a0);
        } else {
          _tmp9 = ev(*b0);
        }
      } else {
        _tmp9 = std::optional<uint64_t>();
      }
      if (_tmp9.has_value()) {
        const uint64_t &a1 = *_tmp9;
        _stack.emplace_back(_after_second_test{a1});
        _stack.emplace_back(_call{&b});
      } else {
        _result = std::optional<bool>();
      }
    } else if (std::holds_alternative<_after_second_test>(_popped)) {
      auto [a1] = std::move(std::get<_after_second_test>(_popped));
      _stack.pop_back();
      _result = bind<bool, bool>(_result, [=](bool t) {
        return std::make_optional<bool>(t && a1 == UINT64_C(0));
      });
    } else {
      auto [a0] = std::move(std::get<_after_test_in_Some_2>(_popped));
      _stack.pop_back();
      _result = bind<bool, bool>(_result, [=](bool t) {
        return std::make_optional<bool>(t && a0 == UINT64_C(0));
      });
    }
  }
  return _result;
}
