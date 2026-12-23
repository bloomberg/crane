#include "parametric_function_field_binder_type.h"

uint64_t ParametricFunctionFieldBinderType::run(
    const List<uint64_t> &l,
    const ParametricFunctionFieldBinderType::w<uint64_t> &t0) {
  if (std::holds_alternative<
          ParametricFunctionFieldBinderType::w<uint64_t>::Stop>(t0.v())) {
    const auto &[a] =
        std::get<ParametricFunctionFieldBinderType::w<uint64_t>::Stop>(t0.v());
    return a;
  } else {
    const auto &[n, k] =
        std::get<ParametricFunctionFieldBinderType::w<uint64_t>::Ask>(t0.v());
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return 0;
    }
    const auto &[x, r] = std::get<List<uint64_t>::Cons>(l.v());
    return run(*r, k(n + x));
  }
}
