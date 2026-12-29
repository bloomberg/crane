#include "wide_capture_frame.h"

uint64_t WideCaptureFrame::levels(uint64_t n, const WideCaptureFrame::wide &w,
                                  const WideCaptureFrame::query &q) {
  if (n == 0) {
    return 0;
  }
  uint64_t m = n - 1;
  return walk(
      crane::compact_closure([&]() {
        return [=, w = w](WideCaptureFrame::query _x0) -> uint64_t {
          return levels(m, w, _x0);
        };
      }),
      w,
      q);
}

uint64_t WideCaptureFrame::levels_by(
    const crane::fn<uint64_t(crane::fn<uint64_t(WideCaptureFrame::query)>,
                             WideCaptureFrame::query)> &step,
    uint64_t n, const WideCaptureFrame::query &q) {
  if (n == 0) {
    return 0;
  }
  uint64_t m = n - 1;
  return step(
      [=, step = step](WideCaptureFrame::query _x0) -> uint64_t {
        return levels_by(step, m, _x0);
      },
      q);
}

uint64_t WideCaptureFrame::levels_once(uint64_t n,
                                       const WideCaptureFrame::wide &w,
                                       const WideCaptureFrame::query &q) {
  return levels_by(
      [=, w = w](const crane::fn<uint64_t(WideCaptureFrame::query)> &rq,
                 const WideCaptureFrame::query &q0) { return walk(rq, w, q0); },
      n,
      q);
}

uint64_t WideCaptureFrame::levels_ref(const WideCaptureFrame::stepper &e,
                                      uint64_t n,
                                      const WideCaptureFrame::query &q) {
  if (n == 0) {
    return 0;
  }
  uint64_t m = n - 1;
  return e.step_of(
      crane::compact_closure([&]() {
        return [=, e = e](WideCaptureFrame::query _x0) -> uint64_t {
          return levels_ref(e, m, _x0);
        };
      }),
      q);
}

WideCaptureFrame::query WideCaptureFrame::nest(uint64_t n,
                                               WideCaptureFrame::query q) {
  WideCaptureFrame::query cur_q = std::move(q);
  while (n != 0) {
    cur_q = query::nest(std::move(cur_q));
    --n;
  }
  return cur_q;
}

uint64_t WideCaptureFrame::t(uint64_t n) {
  return levels(n + 1, start, nest(n, query::leaf(1)));
}

uint64_t WideCaptureFrame::u(uint64_t n) {
  return levels_once(n + 1, start, nest(n, query::leaf(1)));
}

uint64_t WideCaptureFrame::v(uint64_t n) {
  return levels_ref(
      stepper{
          [](const crane::fn<uint64_t(WideCaptureFrame::query)> &rq,
             const WideCaptureFrame::query &q0) {
            return walk(rq, start, q0);
          }},
      n + 1,
      nest(n, query::leaf(1)));
}
