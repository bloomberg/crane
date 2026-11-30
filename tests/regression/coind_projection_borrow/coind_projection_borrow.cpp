#include "coind_projection_borrow.h"

CoindProjectionBorrow::Stream::stream
CoindProjectionBorrow::skip2(const CoindProjectionBorrow::Stream::stream &s) {
  return s.tl().tl();
}

uint64_t
CoindProjectionBorrow::third(const CoindProjectionBorrow::Stream::stream &s) {
  return skip2(s).hd();
}

uint64_t
CoindProjectionBorrow::sum_two(const CoindProjectionBorrow::Stream::stream &s) {
  return s.hd() + s.tl().hd();
}
