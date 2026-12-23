#include "local_fixpoint_unread_action_parameter_capture.h"

uint64_t LocalFixpointUnreadActionParameterCapture::p(uint64_t a) {
  uint64_t n = 1;
  const crane::fn<uint64_t(std::monostate)> &_x =
      [](std::monostate) { return UINT64_C(0); };
  uint64_t cur_n = n;
  while (cur_n != 0) {
    --cur_n;
  }
  return a;
}

uint64_t LocalFixpointUnreadActionParameterCapture::t() { return p(4); }
