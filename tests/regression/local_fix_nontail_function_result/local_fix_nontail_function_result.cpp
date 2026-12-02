#include "local_fix_nontail_function_result.h"

List<LocalFixNontailFunctionResult::pt> LocalFixNontailFunctionResult::h6a(
    uint64_t n, const LocalFixNontailFunctionResult::tree &x) {
  if (n == 0) {
    return List<LocalFixNontailFunctionResult::pt>::nil();
  }
  uint64_t m = n - 1;
  auto go_impl =
      [](auto &_self_go, List<uint64_t> l,
         crane::fn<List<LocalFixNontailFunctionResult::pt>(
             LocalFixNontailFunctionResult::tree)> acc,
         LocalFixNontailFunctionResult::tree x0)
          -> List<LocalFixNontailFunctionResult::pt> {
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v_mut())) {
          return acc(std::move(x0));
        } else {
          auto &[x1, r] = std::get<List<uint64_t>::Cons>(l.v_mut());
          const List<uint64_t> &r_value = *r;
          crane::fn<List<LocalFixNontailFunctionResult::pt>(
              LocalFixNontailFunctionResult::tree)> rv =
              [=, r_value = r_value, acc = std::move(acc)](
                  LocalFixNontailFunctionResult::tree _pa0) {
                return _self_go(_self_go, r_value, std::move(acc), _pa0);
              };
          auto go2 =
              [](const List<uint64_t> &l2,
                 const crane::fn<List<LocalFixNontailFunctionResult::pt>(
                     LocalFixNontailFunctionResult::tree)> &a2,
                 const LocalFixNontailFunctionResult::tree &x2)
                  -> List<LocalFixNontailFunctionResult::pt> {
                // Tail recursion as a loop.
                const List<uint64_t> *cur_l2 = &l2;
                while (true) {
                  if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2->v())) {
                    return a2(x2);
                  } else {
                    const auto &[_, r2] =
                        std::get<List<uint64_t>::Cons>(cur_l2->v());
                    cur_l2 = r2.get();
                  }
                }
              };
          return go2(List<uint64_t>::cons(std::move(x1), List<uint64_t>::nil()),
                     std::move(rv), std::move(x0));
        }
      };
  List<uint64_t> l0 = List<uint64_t>::cons(
      UINT64_C(1), List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil()));
  crane::fn<List<LocalFixNontailFunctionResult::pt>(
      LocalFixNontailFunctionResult::tree)> acc0 =
      [=](LocalFixNontailFunctionResult::tree _x0)
          -> List<LocalFixNontailFunctionResult::pt> { return h6b(m, _x0); };
  LocalFixNontailFunctionResult::tree x3 = x;
  return go_impl(go_impl, std::move(l0), std::move(acc0), std::move(x3));
}

List<LocalFixNontailFunctionResult::pt> LocalFixNontailFunctionResult::h6b(
    uint64_t n, const LocalFixNontailFunctionResult::tree &x) {
  if (n == 0) {
    return List<LocalFixNontailFunctionResult::pt>::cons(
        pt{UINT64_C(0), true}, List<LocalFixNontailFunctionResult::pt>::nil());
  }
  uint64_t m = n - 1;
  return h6a(m, x);
}

List<LocalFixNontailFunctionResult::pt> LocalFixNontailFunctionResult::k1(
    uint64_t n, const LocalFixNontailFunctionResult::tree &x) {
  if (n == 0) {
    return List<LocalFixNontailFunctionResult::pt>::nil();
  }
  uint64_t m = n - 1;
  auto go_impl =
      [](auto &_self_go, List<uint64_t> l,
         crane::fn<List<LocalFixNontailFunctionResult::pt>(
             LocalFixNontailFunctionResult::tree)> acc,
         LocalFixNontailFunctionResult::tree x0)
          -> List<LocalFixNontailFunctionResult::pt> {
        if (std::holds_alternative<List<uint64_t>::Nil>(l.v_mut())) {
          return acc(std::move(x0));
        } else {
          auto &[x1, r] = std::get<List<uint64_t>::Cons>(l.v_mut());
          const List<uint64_t> &r_value = *r;
          auto go2 = [=, r_value = r_value](
              List<uint64_t> l2,
              crane::fn<List<LocalFixNontailFunctionResult::pt>(
                  LocalFixNontailFunctionResult::tree)> a2,
              LocalFixNontailFunctionResult::tree x2)
              -> List<LocalFixNontailFunctionResult::pt> {
            // Tail recursion as a loop.
            List<uint64_t> cur_l2 = std::move(l2);
            while (true) {
              if (std::holds_alternative<List<uint64_t>::Nil>(cur_l2.v_mut())) {
                return _self_go(_self_go, r_value, std::move(a2),
                                std::move(x2));
              } else {
                auto &[_, r2] = std::get<List<uint64_t>::Cons>(cur_l2.v_mut());
                cur_l2 = List<uint64_t>(*r2);
              }
            }
          };
          crane::fn<List<LocalFixNontailFunctionResult::pt>(
              LocalFixNontailFunctionResult::tree)> rv =
              [=, acc = std::move(acc), go2 = std::move(go2)](
                  LocalFixNontailFunctionResult::tree _pa0) {
                return go2(List<uint64_t>::cons(x1, List<uint64_t>::nil()),
                           std::move(acc), _pa0);
              };
          return x1 == 7 ? List<LocalFixNontailFunctionResult::pt>::nil()
                         : rv(std::move(x0));
        }
      };
  List<uint64_t> l0 = List<uint64_t>::cons(
      UINT64_C(1), List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil()));
  crane::fn<List<LocalFixNontailFunctionResult::pt>(
      LocalFixNontailFunctionResult::tree)> acc0 =
      [=](LocalFixNontailFunctionResult::tree _x0)
          -> List<LocalFixNontailFunctionResult::pt> { return k1(m, _x0); };
  LocalFixNontailFunctionResult::tree x3 = x;
  return go_impl(go_impl, std::move(l0), std::move(acc0), std::move(x3));
}
