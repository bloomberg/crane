#include "mutual_st_frame_plan_binder.h"

MutualStFramePlanBinder::st<MutualStFramePlanBinder::ptree<uint64_t>>
MutualStFramePlanBinder::h4a(const List<MutualStFramePlanBinder::tree> &n50) {
  // Explicit stack for the non-tail recursion of h4a.
  struct _call {
    const List<MutualStFramePlanBinder::tree> *n50;
  };

  struct _call_go65 {
    MutualStFramePlanBinder::st<MutualStFramePlanBinder::ptree<uint64_t>> _x0;
    List<std::pair<bool, MutualStFramePlanBinder::tree>> l66;
    std::shared_ptr<List<MutualStFramePlanBinder::tree>> r64;
  };

  struct _after_first_h4a {
    std::shared_ptr<List<MutualStFramePlanBinder::tree>> r64;
  };

  using _frame = std::variant<_call, _call_go65, _after_first_h4a>;
  MutualStFramePlanBinder::st<MutualStFramePlanBinder::ptree<uint64_t>> _result{};
  crane::small_vector<_frame> _stack;
  _stack.emplace_back(_call{&n50});
  while (!_stack.empty()) {
    _frame &_popped = _stack.back();
    if (std::holds_alternative<_call>(_popped)) {
      auto [n50_ptr] = std::move(std::get<_call>(_popped));
      _stack.pop_back();
      const List<MutualStFramePlanBinder::tree> &n50 = *n50_ptr;
      if (std::holds_alternative<List<MutualStFramePlanBinder::tree>::Nil>(
              n50.v())) {
        _result = sret<MutualStFramePlanBinder::ptree<uint64_t>>(
            ptree<uint64_t>::pleaf());
      } else {
        const auto &[_, r64] =
            std::get<List<MutualStFramePlanBinder::tree>::Cons>(n50.v());
        _stack.emplace_back(_after_first_h4a{r64});
        _stack.emplace_back(_call{r64.get()});
      }
    } else if (std::holds_alternative<_call_go65>(_popped)) {
      auto [_x0, l66, r64] = std::move(std::get<_call_go65>(_popped));
      _stack.pop_back();
      if (std::holds_alternative<
              List<std::pair<bool, MutualStFramePlanBinder::tree>>::Nil>(
              l66.v())) {
        _stack.emplace_back(_call{crane_raw(r64)});
      } else {
        const auto &[_, rest69] =
            std::get<List<std::pair<bool,
                                    MutualStFramePlanBinder::tree>>::Cons>(
                l66.v());
        _stack.emplace_back(_call_go65{
            sret<MutualStFramePlanBinder::ptree<uint64_t>>(
                ptree<uint64_t>::pleaf()),
            *rest69, std::move(r64)});
      }
    } else {
      auto [r64] = std::move(std::get<_after_first_h4a>(_popped));
      _stack.pop_back();
      _stack.emplace_back(_call_go65{
          std::move(_result),
          List<std::pair<bool, MutualStFramePlanBinder::tree>>::nil(),
          std::move(r64)});
    }
  }
  return _result;
}

uint64_t
MutualStFramePlanBinder::h4b(const List<MutualStFramePlanBinder::tree> &n76) {
  if (std::holds_alternative<List<MutualStFramePlanBinder::tree>::Nil>(n76.v())) {
    return 9;
  } else {
    return List<std::pair<uint64_t, MutualStFramePlanBinder::pt>>::cons(
        std::make_pair(UINT64_C(7), pt{UINT64_C(6), true}),
        List<std::pair<uint64_t, MutualStFramePlanBinder::pt>>::cons(
            std::make_pair(UINT64_C(5), pt{UINT64_C(0), true}),
            List<std::pair<uint64_t,
                           MutualStFramePlanBinder::pt>>::nil()))
               .template fold_left<uint64_t>(
        [](uint64_t, std::pair<uint64_t, MutualStFramePlanBinder::pt>) {
          return mconcat<MutualStFramePlanBinder::mon_nat, uint64_t>(
              List<uint64_t>::cons(
                  UINT64_C(252),
                  List<uint64_t>::cons(
                      UINT64_C(8), List<uint64_t>::cons(
                                       UINT64_C(42),
                                       List<uint64_t>::cons(
                                           UINT64_C(5),
                                           List<uint64_t>::nil())))));
        },
        []() {
          auto go89 = [](const List<Sum<uint64_t, uint64_t>> &l90,
                         uint64_t acc91) -> uint64_t {
            // Tail recursion as a loop.
            const List<Sum<uint64_t, uint64_t>> *cur_l90 = &l90;
            while (true) {
              if (std::holds_alternative<List<Sum<uint64_t, uint64_t>>::Nil>(
                      cur_l90->v())) {
                auto go94 =
                    [](const List<bool> &l95, uint64_t acc96) -> uint64_t {
                      // Tail recursion as a loop.
                      const List<bool> *cur_l95 = &l95;
                      while (true) {
                        if (std::holds_alternative<List<bool>::Nil>(
                                cur_l95->v())) {
                          return acc96;
                        } else {
                          const auto &[_, rest98] =
                              std::get<List<bool>::Cons>(cur_l95->v());
                          cur_l95 = rest98.get();
                        }
                      }
                    };
                return go94(
                    List<bool>::cons(
                        true,
                        List<bool>::cons(
                            true, List<bool>::cons(false, List<bool>::nil()))),
                    acc91);
              } else {
                const auto &[_, rest93] =
                    std::get<List<Sum<uint64_t, uint64_t>>::Cons>(cur_l90->v());
                acc91 = 232;
                cur_l90 = rest93.get();
              }
            }
          };
          return go89(
              List<Sum<uint64_t, uint64_t>>::cons(
                  Sum<uint64_t, uint64_t>::inr(UINT64_C(6)),
                  List<Sum<uint64_t, uint64_t>>::nil()),
              UINT64_C(10));
        }());
  }
}
