#include "stm_tvar_of_function.h"

uint64_t STMTvarOfFunction::fntv() {
  stm::TVar<crane::fn<uint64_t(uint64_t)>> a =
      stm::newTVar<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }));
  crane::fn<uint64_t(uint64_t)> f = stm::readTVar(a);
  return f(UINT64_C(1));
}

uint64_t STMTvarOfFunction::created() {
  return stm::atomically([&] { return fntv(); });
}

uint64_t STMTvarOfFunction::fnw() {
  stm::TVar<crane::fn<uint64_t(uint64_t)>> a =
      stm::newTVar<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return (x + 1); }));
  stm::writeTVar(
      a, crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x + 2; }));
  crane::fn<uint64_t(uint64_t)> f = stm::readTVar(a);
  return f(UINT64_C(1));
}

uint64_t STMTvarOfFunction::written() {
  return stm::atomically([&] { return fnw(); });
}
