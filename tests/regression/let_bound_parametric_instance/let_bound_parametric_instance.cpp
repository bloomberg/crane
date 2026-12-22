#include "let_bound_parametric_instance.h"

uint64_t LetBoundParametricInstance::f(uint64_t n) {
  return dft_opt<LetBoundParametricInstance::dft_nat, uint64_t>::ob(
      std::make_optional<uint64_t>(n)) +
         dft_opt<LetBoundParametricInstance::dft_nat, uint64_t>::ob(
             dft_opt<LetBoundParametricInstance::dft_nat, uint64_t>::dft());
}
