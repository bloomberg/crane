#include "mrec_fact.h"

Itree<crane::obj, uint64_t> MrecFact::fact(uint64_t n) {
  return Recursion::template mrec<MrecFact::call, crane::obj, uint64_t>(
      []<typename T>(std::type_identity<T>,
                     const MrecFact::call &x0_) { return body<T>(x0_); },
      call::fact(n));
}

crane::obj Function::Id_IFun(crane::obj e) { return e; }
