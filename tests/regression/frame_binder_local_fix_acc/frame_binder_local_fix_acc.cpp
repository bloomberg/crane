#include "frame_binder_local_fix_acc.h"

FrameBinderLocalFixAcc::stream FrameBinderLocalFixAcc::sconst(uint64_t n) {
  return stream::lazy_([=]() mutable -> FrameBinderLocalFixAcc::stream::SCons {
    return {n, sconst(n)};
  });
}

FrameBinderLocalFixAcc::stream FrameBinderLocalFixAcc::sfrom(uint64_t n) {
  return stream::lazy_([=]() mutable -> FrameBinderLocalFixAcc::stream::SCons {
    return {n, sfrom(n + 1)};
  });
}

FrameBinderLocalFixAcc::stream
FrameBinderLocalFixAcc::smap(const crane::fn<uint64_t(uint64_t)> &f,
                             const FrameBinderLocalFixAcc::stream &s) {
  const auto &[x, r] = std::get<FrameBinderLocalFixAcc::stream::SCons>(s.v());
  return stream::lazy_(
      [=, f = f]() mutable -> FrameBinderLocalFixAcc::stream::SCons {
        return {f(x), smap(f, r)};
      });
}

List<uint64_t>
FrameBinderLocalFixAcc::stake(uint64_t k,
                              const FrameBinderLocalFixAcc::stream &s) {
  if (k == 0) {
    return List<uint64_t>::nil();
  }
  uint64_t k_ = k - 1;
  const auto &[x, r] = std::get<FrameBinderLocalFixAcc::stream::SCons>(s.v());
  return List<uint64_t>::cons(x, stake(k_, r));
}

uint64_t FrameBinderLocalFixAcc::shd(const FrameBinderLocalFixAcc::stream &s) {
  const auto &[x, _] = std::get<FrameBinderLocalFixAcc::stream::SCons>(s.v());
  return x;
}

FrameBinderLocalFixAcc::stream
FrameBinderLocalFixAcc::stl(const FrameBinderLocalFixAcc::stream &s) {
  const auto &[_, r] = std::get<FrameBinderLocalFixAcc::stream::SCons>(s.v());
  return r;
}
