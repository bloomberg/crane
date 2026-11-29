#include "mrec_fact.h"

/// Factorial through coq-itree's mrec: each recursive call is an event
/// interp_mrec answers by running the body again.  interp_mrec passes
/// iter its step as a lambda, so it is the specialized interpreter that
/// runs here.
Itree<crane::obj, uint64_t> MrecFact::fact(uint64_t n) {
  return Recursion::template mrec<MrecFact::call, crane::obj, uint64_t>(
      []<typename T>(std::type_identity<T>,
                     const MrecFact::call &x0_) { return body<T>(x0_); },
      call::fact(n));
}

crane::obj Function::Id_IFun(crane::obj e) { return e; }
