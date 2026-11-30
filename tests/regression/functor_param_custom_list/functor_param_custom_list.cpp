#include "functor_param_custom_list.h"

bool FunctorParamCustomList::Digits::ok(uint64_t n) { return n < 10; }

bool FunctorParamCustomList::all_digits(const std::deque<uint64_t> &x0_) {
  return DigitsImpl::all_ok(x0_);
}
