#include "dependent_choice_continuation.h"

bool DependentChoiceContinuation::run(
    const DependentChoiceContinuation::MemS<bool> &m) {
  if (std::holds_alternative<DependentChoiceContinuation::MemS<bool>::MRet>(
          m.v())) {
    const auto &[a] =
        std::get<DependentChoiceContinuation::MemS<bool>::MRet>(m.v());
    return a;
  } else {
    const auto &[c, k] =
        std::get<DependentChoiceContinuation::MemS<bool>::Mchoose>(m.v());
    switch (c) {
    case MemC::CNEXT_KEY: {
      return false;
    }
    case MemC::CFRESH_PROV: {
      auto &&_sv0 = k(true);
      if (std::holds_alternative<DependentChoiceContinuation::MemS<bool>::MRet>(
              _sv0.v())) {
        const auto &[b] =
            std::get<DependentChoiceContinuation::MemS<bool>::MRet>(_sv0.v());
        return b;
      } else {
        return false;
      }
      break;
    }
    default:
      std::unreachable();
    }
  }
}
