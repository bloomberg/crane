#include "translate_alias_source.h"

uint64_t TranslateAliasSource::run(
    uint64_t fuel,
    const Itree<
        Sum1<TranslateAliasSource::CE,
             Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                  crane::obj>,
             crane::obj>,
        uint64_t> &t) {
  if (fuel == 0) {
    return 0;
  }
  uint64_t f = fuel - 1;
  auto &&_sv = t.observe();
  if (std::holds_alternative<ItreeF<
          Sum1<TranslateAliasSource::CE,
               Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                    crane::obj>,
               crane::obj>,
          uint64_t,
          Itree<Sum1<TranslateAliasSource::CE,
                     Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                          crane::obj>,
                     crane::obj>,
                uint64_t>>::RetF>(_sv.v())) {
    const auto &[r] = std::get<ItreeF<
        Sum1<TranslateAliasSource::CE,
             Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                  crane::obj>,
             crane::obj>,
        uint64_t,
        Itree<Sum1<TranslateAliasSource::CE,
                   Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                        crane::obj>,
                   crane::obj>,
              uint64_t>>::RetF>(_sv.v());
    return r;
  } else if (
      std::holds_alternative<ItreeF<
          Sum1<TranslateAliasSource::CE,
               Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                    crane::obj>,
               crane::obj>,
          uint64_t,
          Itree<Sum1<TranslateAliasSource::CE,
                     Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                          crane::obj>,
                     crane::obj>,
                uint64_t>>::TauF>(_sv.v())) {
    const auto &[t_] = std::get<ItreeF<
        Sum1<TranslateAliasSource::CE,
             Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                  crane::obj>,
             crane::obj>,
        uint64_t,
        Itree<Sum1<TranslateAliasSource::CE,
                   Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                        crane::obj>,
                   crane::obj>,
              uint64_t>>::TauF>(_sv.v());
    return run(f, t_);
  } else {
    const auto &[e, k] = std::get<ItreeF<
        Sum1<TranslateAliasSource::CE,
             Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                  crane::obj>,
             crane::obj>,
        uint64_t,
        Itree<Sum1<TranslateAliasSource::CE,
                   Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                        crane::obj>,
                   crane::obj>,
              uint64_t>>::VisF>(_sv.v());
    if (std::holds_alternative<
            Sum1<TranslateAliasSource::CE,
                 Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                      crane::obj>,
                 crane::obj>::Inl1>(e.v())) {
      return 0;
    } else {
      const auto &[s] = std::get<Sum1<
          TranslateAliasSource::CE,
          Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE, crane::obj>,
          crane::obj>::Inr1>(e.v());
      if (std::holds_alternative<
              Sum1<TranslateAliasSource::AE, TranslateAliasSource::BE,
                   crane::obj>::Inl1>(s.v())) {
        return run(f, k(UINT64_C(41)));
      } else {
        return 0;
      }
    }
  }
}
