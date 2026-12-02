#include "nontail_fold_resume_plan.h"

List<NontailFoldResumePlan::pt> NontailFoldResumePlan::g4(uint64_t n80,
                                                          int64_t x) {
  if (n80 == 0) {
    return List<NontailFoldResumePlan::pt>::nil();
  }
  uint64_t m81 = n80 - 1;
  auto go92_impl =
      [=](auto &_self_go92, List<NontailFoldResumePlan::pt> l93,
          crane::fn<List<NontailFoldResumePlan::pt>(int64_t)> acc94,
          int64_t x0) -> List<NontailFoldResumePlan::pt> {
        if (std::holds_alternative<List<NontailFoldResumePlan::pt>::Nil>(
                l93.v_mut())) {
          return g4(m81, x0);
        } else {
          auto &[_, rest96] =
              std::get<List<NontailFoldResumePlan::pt>::Cons>(l93.v_mut());
          const List<NontailFoldResumePlan::pt> &rest96_value = *rest96;
          crane::fn<List<NontailFoldResumePlan::pt>(int64_t)> rv97 =
              [=, rest96_value = rest96_value, acc94 = std::move(acc94)](
                  int64_t _pa0) {
                return _self_go92(_self_go92, rest96_value, std::move(acc94),
                                  _pa0);
              };
          return List<List<uint64_t>>::nil().template fold_right<
              crane::fn<List<NontailFoldResumePlan::pt>(int64_t)>>(
              [](List<uint64_t>,
                 crane::fn<List<NontailFoldResumePlan::pt>(int64_t)> acc100) {
                return acc100;
              },
              std::move(rv97))(x0);
        }
      };
  List<NontailFoldResumePlan::pt> l94 = List<NontailFoldResumePlan::pt>::nil();
  crane::fn<List<NontailFoldResumePlan::pt>(int64_t)> acc95 =
      [](int64_t) { return List<NontailFoldResumePlan::pt>::nil(); };
  return go92_impl(go92_impl, std::move(l94), std::move(acc95), x);
}
