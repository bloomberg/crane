#include "nested_binder_scope_check.h"

NestedBinderScopeCheck::pt NestedBinderScopeCheck::f(uint64_t a) {
  NestedBinderScopeCheck::pt p;
  NestedBinderScopeCheck::pt q = pt{UINT64_C(0), true};
  p = pt{UINT64_C(0), std::move(q).py};
  return pt{a, std::move(p).py};
}

bool NestedBinderScopeCheck::g(uint64_t) {
  List<uint64_t> l = List<uint64_t>::nil();
  bool acc;
  List<uint64_t> l0 = List<uint64_t>::nil();
  bool acc0 = true;
  acc = (std::holds_alternative<typename List<uint64_t>::Nil>(l0.v()) ? true
                                                                      : acc0);
  if (std::holds_alternative<typename List<uint64_t>::Nil>(l.v_mut())) {
    return acc;
  } else {
    return true;
  }
}
