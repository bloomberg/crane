#include "itree_ret_family_from_result.h"

uint64_t ItreeRetFamilyFromResult::result(
    uint64_t fuel, const Itree<Sum1<ItreeRetFamilyFromResult::AE,
                                    ItreeRetFamilyFromResult::BE, crane::obj>,
                               Sum<uint64_t, uint64_t>> &t) {
  if (fuel == 0) {
    return 0;
  }
  uint64_t f = fuel - 1;
  auto &&_sv = t.observe();
  if (std::holds_alternative<
          ItreeF<Sum1<ItreeRetFamilyFromResult::AE,
                      ItreeRetFamilyFromResult::BE, crane::obj>,
                 Sum<uint64_t, uint64_t>,
                 Itree<Sum1<ItreeRetFamilyFromResult::AE,
                            ItreeRetFamilyFromResult::BE, crane::obj>,
                       Sum<uint64_t, uint64_t>>>::RetF>(_sv.v())) {
    const auto &[r] = std::get<
        ItreeF<Sum1<ItreeRetFamilyFromResult::AE, ItreeRetFamilyFromResult::BE,
                    crane::obj>,
               Sum<uint64_t, uint64_t>,
               Itree<Sum1<ItreeRetFamilyFromResult::AE,
                          ItreeRetFamilyFromResult::BE, crane::obj>,
                     Sum<uint64_t, uint64_t>>>::RetF>(_sv.v());
    if (std::holds_alternative<Sum<uint64_t, uint64_t>::Inl>(r.v())) {
      const auto &[n] = std::get<Sum<uint64_t, uint64_t>::Inl>(r.v());
      return 100 + n;
    } else {
      const auto &[n] = std::get<Sum<uint64_t, uint64_t>::Inr>(r.v());
      return n;
    }
  } else if (std::holds_alternative<ItreeF<
                 Sum1<ItreeRetFamilyFromResult::AE,
                      ItreeRetFamilyFromResult::BE, crane::obj>,
                 Sum<uint64_t, uint64_t>,
                 Itree<Sum1<ItreeRetFamilyFromResult::AE,
                            ItreeRetFamilyFromResult::BE, crane::obj>,
                       Sum<uint64_t, uint64_t>>>::TauF>(_sv.v())) {
    const auto &[t_] = std::get<
        ItreeF<Sum1<ItreeRetFamilyFromResult::AE, ItreeRetFamilyFromResult::BE,
                    crane::obj>,
               Sum<uint64_t, uint64_t>,
               Itree<Sum1<ItreeRetFamilyFromResult::AE,
                          ItreeRetFamilyFromResult::BE, crane::obj>,
                     Sum<uint64_t, uint64_t>>>::TauF>(_sv.v());
    return result(f, t_);
  } else {
    return 0;
  }
}
