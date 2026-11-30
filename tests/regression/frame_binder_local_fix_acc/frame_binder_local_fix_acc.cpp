#include "frame_binder_local_fix_acc.h"

FrameBinderLocalFixAcc::stream FrameBinderLocalFixAcc::sconst(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename FrameBinderLocalFixAcc::stream::SCons {
        return {n, sconst(n)};
      });
}

FrameBinderLocalFixAcc::stream FrameBinderLocalFixAcc::sfrom(uint64_t n) {
  return stream::lazy_(
      [=]() mutable -> typename FrameBinderLocalFixAcc::stream::SCons {
        return {n, sfrom((n + 1))};
      });
}

FrameBinderLocalFixAcc::stream
FrameBinderLocalFixAcc::smap(const crane::fn<uint64_t(uint64_t)> &f,
                             const FrameBinderLocalFixAcc::stream &s) {
  const auto &[a0, a1] =
      std::get<typename FrameBinderLocalFixAcc::stream::SCons>(s.v());
  return stream::lazy_(
      [=,
       f = f]() mutable -> typename FrameBinderLocalFixAcc::stream::SCons {
        return {f(a0), smap(f, a1)};
      });
}

List<uint64_t>
FrameBinderLocalFixAcc::stake(uint64_t k,
                              const FrameBinderLocalFixAcc::stream &s) {
  if (k <= 0) {
    return List<uint64_t>::nil();
  }
  uint64_t k_ = k - 1;
  const auto &[a0, a1] =
      std::get<typename FrameBinderLocalFixAcc::stream::SCons>(s.v());
  return List<uint64_t>::cons(a0, stake(k_, a1));
}

uint64_t FrameBinderLocalFixAcc::shd(const FrameBinderLocalFixAcc::stream &s) {
  const auto &[a0, _] =
      std::get<typename FrameBinderLocalFixAcc::stream::SCons>(s.v());
  return a0;
}

FrameBinderLocalFixAcc::stream
FrameBinderLocalFixAcc::stl(const FrameBinderLocalFixAcc::stream &s) {
  const auto &[_, a1] =
      std::get<typename FrameBinderLocalFixAcc::stream::SCons>(s.v());
  return a1;
}
