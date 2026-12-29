#include <wide_capture_frame.h>

#include <cassert>

int main() {
  assert(WideCaptureFrame::t(6000) == 6004u);
  assert(WideCaptureFrame::u(6000) == 6004u);
  assert(WideCaptureFrame::v(6000) == 6004u);
  return 0;
}
