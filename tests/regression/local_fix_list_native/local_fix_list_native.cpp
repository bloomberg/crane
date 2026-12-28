#include "local_fix_list_native.h"

List<std::pair<LocalFixListNative::expr, LocalFixListNative::expr>>
LocalFixListNative::arms(
    uint64_t n,
    List<std::pair<LocalFixListNative::expr, LocalFixListNative::expr>> acc) {
  List<std::pair<LocalFixListNative::expr, LocalFixListNative::expr>> cur_acc =
      std::move(acc);
  while (n != 0) {
    cur_acc = List<
        std::pair<LocalFixListNative::expr, LocalFixListNative::expr>>::cons(
        std::make_pair(expr::lit(1), expr::neg(expr::lit(2))),
        std::move(cur_acc));
    --n;
  }
  return cur_acc;
}

uint64_t LocalFixListNative::count(const LocalFixListNative::res<
    std::pair<LocalFixListNative::expr, List<uint64_t>>> &r) {
  if (std::holds_alternative<LocalFixListNative::res<
          std::pair<LocalFixListNative::expr, List<uint64_t>>>::Err>(r.v())) {
    return 0;
  }
  const auto &[a] = std::get<LocalFixListNative::res<
      std::pair<LocalFixListNative::expr, List<uint64_t>>>::Ok>(r.v());
  const auto &[e, _] = a;
  if (std::holds_alternative<LocalFixListNative::expr::Case>(e.v())) {
    const auto &[ws] = std::get<LocalFixListNative::expr::Case>(e.v());
    return ws->template fold_left<uint64_t>(
        [](uint64_t a0,
           std::pair<LocalFixListNative::expr, LocalFixListNative::expr>) {
          return a0 + 1;
        },
        UINT64_C(0));
  } else {
    return 0;
  }
}

uint64_t LocalFixListNative::local(uint64_t n) {
  return count(
      expr::Case_(arms(n, List<std::pair<LocalFixListNative::expr,
                                         LocalFixListNative::expr>>::nil()))
          .walk(List<uint64_t>::nil()));
}

uint64_t LocalFixListNative::top(uint64_t n) {
  return count(
      expr::Case_(arms(n, List<std::pair<LocalFixListNative::expr,
                                         LocalFixListNative::expr>>::nil()))
          .twalk(List<uint64_t>::nil()));
}

LocalFixListNative::res<uint64_t> LocalFixListNative::step(uint64_t x) {
  return x == 7 ? res<uint64_t>::err(x) : res<uint64_t>::ok(x + 1);
}

uint64_t LocalFixListNative::flat(uint64_t n) {
  auto go =
      [&](const List<uint64_t> &l) -> LocalFixListNative::res<List<uint64_t>> {
        // _stack holds the calls still to run and the work left after each.
        struct _call {
          const List<uint64_t> *l;
        };

        struct _after_go {
          uint64_t a;
        };

        using _frame = std::variant<_call, _after_go>;
        LocalFixListNative::res<List<uint64_t>> _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{&l});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            const List<uint64_t> &l = *std::get<_call>(_popped).l;
            _stack.pop_back();
            if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
              _result = res<List<uint64_t>>::ok(List<uint64_t>::nil());
            } else {
              const auto &[x, tl] = std::get<List<uint64_t>::Cons>(l.v());
              auto &&_sv0 = step(x);
              if (std::holds_alternative<LocalFixListNative::res<uint64_t>::Ok>(
                      _sv0.v())) {
                const auto &[a] =
                    std::get<LocalFixListNative::res<uint64_t>::Ok>(_sv0.v());
                _stack.emplace_back(_after_go{a});
                _stack.emplace_back(_call{tl.get()});
              } else {
                const auto &[n0] =
                    std::get<LocalFixListNative::res<uint64_t>::Err>(_sv0.v());
                _result = res<List<uint64_t>>::err(n0);
              }
            }
          } else {
            auto [a] = std::move(std::get<_after_go>(_popped));
            _stack.pop_back();
            _result = _result.template bind<List<uint64_t>>(
                [=](const List<uint64_t> &r) {
                  return res<List<uint64_t>>::ok(List<uint64_t>::cons(a, r));
                });
          }
        }
        return _result;
      };
  auto &&_sv0 = go(ListDef::repeat<uint64_t>(1, n));
  if (std::holds_alternative<LocalFixListNative::res<List<uint64_t>>::Err>(
          _sv0.v())) {
    return 0;
  } else {
    const auto &[l] =
        std::get<LocalFixListNative::res<List<uint64_t>>::Ok>(_sv0.v());
    return l.length();
  }
}
