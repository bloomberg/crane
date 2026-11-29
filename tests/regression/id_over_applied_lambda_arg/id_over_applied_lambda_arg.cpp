#include "id_over_applied_lambda_arg.h"

uint64_t IdOverAppliedLambdaArg::one_arg(uint64_t k) {
  return Datatypes::template id<
      crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>)>>(
      [=](const crane::fn<uint64_t(uint64_t)> &c) { return c(k); })(
      [](uint64_t n) { return n + UINT64_C(1); });
}

uint64_t IdOverAppliedLambdaArg::two_args(uint64_t k) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto id_1 = crane::immortal(Datatypes::template id<
      crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>, uint64_t)>>(
      [](const crane::fn<uint64_t(uint64_t)> &c,
         uint64_t n) { return c(n) + UINT64_C(1); }));
  return id_1([](uint64_t n) { return n; }, k);
}

uint64_t IdOverAppliedLambdaArg::control(uint64_t k) {
  crane::fn<uint64_t(uint64_t)> f = [](uint64_t n) { return n + UINT64_C(1); };
  return Datatypes::template id<
      crane::fn<uint64_t(crane::fn<uint64_t(uint64_t)>)>>(
      [=](const crane::fn<uint64_t(uint64_t)> &c) { return c(k); })(
      std::move(f));
}
