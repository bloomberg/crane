#include "local_fixpoint_unread_action_parameter_capture.h"

uint64_t LocalFixpointUnreadActionParameterCapture::p(uint64_t a) {
  return p_crane_go<uint64_t>(
      UINT64_C(1),
      [](std::monostate) { return UINT64_C(0); },
      a);
}

uint64_t LocalFixpointUnreadActionParameterCapture::t() { return p(4); }
