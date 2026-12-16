#include "param_moved_into_direct_call.h"

ParamMovedIntoDirectCall::expr
ParamMovedIntoDirectCall::ie(List<uint64_t> env,
                             const ParamMovedIntoDirectCall::expr &e) {
  // _stack holds the calls still to run and the work left after each.
  struct _call {
    const ParamMovedIntoDirectCall::expr *e;
    List<uint64_t> env;
  };

  struct _call_go {
    const List<ParamMovedIntoDirectCall::expr> *xs;
    List<uint64_t> prev;
    List<uint64_t> env;
  };

  struct _after_first_ie {
    List<uint64_t> env;
    const ParamMovedIntoDirectCall::expr *b;
  };

  struct _after_second_ie {
    ParamMovedIntoDirectCall::expr ie_result;
  };

  struct _after_first_go {
    List<uint64_t> env;
    const ParamMovedIntoDirectCall::expr *b;
    List<uint64_t> ns;
  };

  struct _after_second_ie_in_Bind {
    List<uint64_t> ns;
    List<ParamMovedIntoDirectCall::expr> go_result;
  };

  struct _after_first_ie_in_Cons {
    List<uint64_t> env;
    List<uint64_t> prev;
    const List<ParamMovedIntoDirectCall::expr> *tl;
  };

  struct _after_second_go {
    ParamMovedIntoDirectCall::expr ie_result;
  };

  using _frame = std::variant<
      _call, _call_go, _after_first_ie, _after_second_ie, _after_first_go,
      _after_second_ie_in_Bind, _after_first_ie_in_Cons, _after_second_go>;
  ParamMovedIntoDirectCall::expr _result{};
  List<ParamMovedIntoDirectCall::expr> _result_go{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&e, std::move(env)});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      const ParamMovedIntoDirectCall::expr &e = *std::get<_call>(_popped).e;
      auto [_, env] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<ParamMovedIntoDirectCall::expr::Leaf>(e.v())) {
        const auto &[n] = std::get<ParamMovedIntoDirectCall::expr::Leaf>(e.v());
        _result = expr::leaf(n + env.length());
      } else if (std::holds_alternative<ParamMovedIntoDirectCall::expr::Node>(
                     e.v())) {
        const auto &[a, b] =
            std::get<ParamMovedIntoDirectCall::expr::Node>(e.v());
        _stack.emplace_back(_after_first_ie{env, b.get()});
        _stack.emplace_back(_call{a.get(), std::move(env)});
      } else if (std::holds_alternative<ParamMovedIntoDirectCall::expr::Sub>(
                     e.v())) {
        const auto &[s] = std::get<ParamMovedIntoDirectCall::expr::Sub>(e.v());
        const auto &[l, fs] =
            std::get<ParamMovedIntoDirectCall::spec::Spec0>(s->v());
        _result = expr::sub(spec::spec0(
            ilst(env, *l),
            fs->template map<ParamMovedIntoDirectCall::expr>(
                [=](ParamMovedIntoDirectCall::expr _x0)
                    -> ParamMovedIntoDirectCall::expr {
                  return ie(env, _x0);
                })));
      } else {
        const auto &[ns, es, b] =
            std::get<ParamMovedIntoDirectCall::expr::Bind>(e.v());
        _stack.emplace_back(_after_first_go{env, b.get(), ns});
        _stack.emplace_back(
            _call_go{es.get(), List<uint64_t>::nil(), std::move(env)});
      }
    } else if (std::holds_alternative<_call_go>(_popped)) {
      const List<ParamMovedIntoDirectCall::expr> &xs =
          *std::get<_call_go>(_popped).xs;
      auto [_, prev, env] = std::move(std::get<_call_go>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<List<ParamMovedIntoDirectCall::expr>::Nil>(
              xs.v())) {
        _result_go = List<ParamMovedIntoDirectCall::expr>::nil();
      } else {
        const auto &[x, tl] =
            std::get<List<ParamMovedIntoDirectCall::expr>::Cons>(xs.v());
        _stack.emplace_back(_after_first_ie_in_Cons{env, prev, tl.get()});
        _stack.emplace_back(_call{&x, prev.app(env)});
      }
    } else if (std::holds_alternative<_after_first_ie>(_popped)) {
      const ParamMovedIntoDirectCall::expr &b =
          *std::get<_after_first_ie>(_popped).b;
      auto [env, _] = std::move(std::get<_after_first_ie>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_ie{std::move(_result)});
      _stack.emplace_back(_call{&b, std::move(env)});
    } else if (std::holds_alternative<_after_second_ie>(_popped)) {
      auto [ie_result] = std::move(std::get<_after_second_ie>(_popped));
      _stack.pop_back();
      _result = expr::node(std::move(ie_result), std::move(_result));
    } else if (std::holds_alternative<_after_first_go>(_popped)) {
      const ParamMovedIntoDirectCall::expr &b =
          *std::get<_after_first_go>(_popped).b;
      auto [env, _, ns] = std::move(std::get<_after_first_go>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_ie_in_Bind{ns, std::move(_result_go)});
      _stack.emplace_back(_call{&b, ns.app(std::move(env))});
    } else if (std::holds_alternative<_after_second_ie_in_Bind>(_popped)) {
      auto [ns, go_result] =
          std::move(std::get<_after_second_ie_in_Bind>(_popped));
      _stack.pop_back();
      _result =
          expr::bind(std::move(ns), std::move(go_result), std::move(_result));
    } else if (std::holds_alternative<_after_first_ie_in_Cons>(_popped)) {
      const List<ParamMovedIntoDirectCall::expr> &tl =
          *std::get<_after_first_ie_in_Cons>(_popped).tl;
      auto [env, prev, _] =
          std::move(std::get<_after_first_ie_in_Cons>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_after_second_go{std::move(_result)});
      _stack.emplace_back(_call_go{
          &tl, List<uint64_t>::cons(0, std::move(prev)), std::move(env)});
    } else {
      auto [ie_result] = std::move(std::get<_after_second_go>(_popped));
      _stack.pop_back();
      _result_go = List<ParamMovedIntoDirectCall::expr>::cons(
          std::move(ie_result), std::move(_result_go));
    }
  }
  return _result;
}

ParamMovedIntoDirectCall::spec
ParamMovedIntoDirectCall::ispec(List<uint64_t> env,
                                const ParamMovedIntoDirectCall::spec &s) {
  const auto &[l, fs] = std::get<ParamMovedIntoDirectCall::spec::Spec0>(s.v());
  return spec::spec0(
      ilst(env, *l),
      fs->template map<ParamMovedIntoDirectCall::expr>(
          [=](ParamMovedIntoDirectCall::expr _x0)
              -> ParamMovedIntoDirectCall::expr { return ie(env, _x0); }));
}

ParamMovedIntoDirectCall::lst
ParamMovedIntoDirectCall::ilst(List<uint64_t> env,
                               const ParamMovedIntoDirectCall::lst &l) {
  if (std::holds_alternative<ParamMovedIntoDirectCall::lst::Star>(l.v())) {
    return lst::star();
  }
  const auto &[xs] = std::get<ParamMovedIntoDirectCall::lst::Items>(l.v());
  return lst::items(
      xs->template map<ParamMovedIntoDirectCall::expr>(
          [=, env = std::move(env)](ParamMovedIntoDirectCall::expr _x0)
              -> ParamMovedIntoDirectCall::expr {
            return ie(std::move(env), _x0);
          }));
}

uint64_t
ParamMovedIntoDirectCall::total(const ParamMovedIntoDirectCall::expr &e) {
  if (std::holds_alternative<ParamMovedIntoDirectCall::expr::Sub>(e.v())) {
    const auto &[s] = std::get<ParamMovedIntoDirectCall::expr::Sub>(e.v());
    const auto &[l, fs] =
        std::get<ParamMovedIntoDirectCall::spec::Spec0>(s->v());
    if (std::holds_alternative<ParamMovedIntoDirectCall::lst::Star>(l->v())) {
      return 0;
    }
    const auto &[xs] = std::get<ParamMovedIntoDirectCall::lst::Items>(l->v());
    return xs->app(*fs).template fold_left<uint64_t>(
        [](uint64_t a, const ParamMovedIntoDirectCall::expr &x) -> uint64_t {
          if (std::holds_alternative<ParamMovedIntoDirectCall::expr::Leaf>(
                  x.v())) {
            const auto &[n] =
                std::get<ParamMovedIntoDirectCall::expr::Leaf>(x.v());
            return a + n;
          } else {
            return a;
          }
        },
        UINT64_C(0));
  } else {
    return 0;
  }
}
