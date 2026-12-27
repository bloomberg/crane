#include "handler_dead_answer_branch.h"

uint64_t HandlerDeadAnswerBranch::use_answer() {
  answer<std::monostate>(CntE::TICK);
  bool b = answer<bool>(CntE::ZERO);
  uint64_t n = answer<uint64_t>(CntE::RD);
  if (b) {
    return 0;
  }
  return n;
}

std::pair<uint64_t, uint64_t> HandlerDeadAnswerBranch::use_count() {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto count_1 =
      crane::immortal(count<std::monostate>(CntE::TICK));
  static const auto count_2 = crane::immortal(count<bool>(CntE::ZERO));
  static const auto count_3 = crane::immortal(count<uint64_t>(CntE::RD));
  auto [s, _] = count_1(UINT64_C(3))();
  auto [s0, b] = count_2(s)();
  if (b) {
    return std::make_pair(UINT64_C(0), UINT64_C(0));
  }
  return count_3(s0)();
}

crane::obj HandlerDeadAnswerBranch::pure(HandlerDeadAnswerBranch::CntE e,
                                         uint64_t n) {
  switch (e) {
  case CntE::TICK: {
    return std::monostate{};
  }
  case CntE::RD: {
    return n + 1;
  }
  case CntE::ZERO: {
    return n == 0;
  }
  default:
    std::unreachable();
  }
}

uint64_t HandlerDeadAnswerBranch::use_pure(uint64_t n) {
  if (crane::any_cast<bool>(pure(CntE::ZERO, n))) {
    return 7;
  }
  return crane::any_cast<uint64_t>(pure(CntE::RD, n));
}
