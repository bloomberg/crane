#include "content_free_class_lambda.h"

uint64_t ContentFreeClassLambda::st_prog(uint64_t n) { return n + 5; }

uint64_t ContentFreeClassLambda::stm_prog(uint64_t n) {
  stm::TVar<uint64_t> x =
      stm::atomically([&] { return stm::newTVar<uint64_t>(n); });
  uint64_t v = stm::atomically([&] { return stm::readTVar(x); });
  return v + 10;
}

uint64_t ContentFreeClassLambda::st_partial(uint64_t n) {
  return [=]() { return st_prog(n); }();
}

uint64_t ContentFreeClassLambda::stm_partial(uint64_t n) {
  return [=]() { return stm_prog(n); }();
}
