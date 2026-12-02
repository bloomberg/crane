#include "mrec_fact.h"

Itree<crane::obj, uint64_t> MrecFact::fact(uint64_t n) {
  return Recursion::mrec<MrecFact::call, crane::obj, uint64_t>(
      []<typename T>(std::type_identity<T>, const MrecFact::call &x) {
        return body<T>(x);
      },
      call::fact(n));
}

crane::obj Function::Id_IFun(crane::obj e) { return e; }
