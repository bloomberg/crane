#include "case_of_case_result_type.h"

uint64_t CaseOfCaseResultType::h(uint64_t n) { return n + 7; }

bool CaseOfCaseResultType::g(uint64_t k, uint64_t n) {
  return k <= [&]() -> uint64_t {
    if (n <= 0) {
      return 0;
    }
    return 12;
  }();
}

bool CaseOfCaseResultType::w(uint64_t k, uint64_t n) {
  return UINT64_C(3) <= [&]() -> uint64_t {
    if (n <= 0) {
      return k;
    }
    return k + 9;
  }();
}

std::pair<uint64_t, uint64_t> CaseOfCaseResultType::t2(uint64_t n) {
  if (n <= 0) {
    return std::make_pair(UINT64_C(0), UINT64_C(0));
  }
  uint64_t m = n - 1;
  return std::make_pair(UINT64_C(0), [&]() -> uint64_t {
    if (m <= 0) {
      return 151;
    }
    return 151;
  }());
}
