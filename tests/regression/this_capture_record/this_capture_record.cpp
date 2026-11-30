#include "this_capture_record.h"

ThisCaptureRecord::callback_rec
ThisCaptureRecord::tree_callbacks(ThisCaptureRecord::tree t, uint64_t flag) {
  if (flag <= 0) {
    return callback_rec{
        [=](uint64_t x) { return x + t.tree_sum(); },
        [=](uint64_t x) { return x * t.tree_sum(); }};
  }
  return callback_rec{
      [=](uint64_t x) { return t.tree_sum() + x; },
      [=](uint64_t) { return t.tree_sum(); }};
}

ThisCaptureRecord::tag ThisCaptureRecord::mk_tag(uint64_t n) {
  return tag::mktag(n);
}
