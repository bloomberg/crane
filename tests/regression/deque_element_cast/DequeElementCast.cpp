#include "DequeElementCast.h"

#include "Specif.h"

namespace DequeElementCast {
uint64_t DequeElementCast::count_items(
    const Specif::SigT<DequeElementCast::Nonterm, crane::obj> &e) {
  const auto &[x, vs] = e;
  switch (x) {
  case Nonterm::NT_ITEM: {
    return 0;
  }
  case Nonterm::NT_ITEMS: {
    return static_cast<uint64_t>(crane::any_cast<std::deque<crane::obj>>(vs)
                                     .size());
  }
  default:
    std::unreachable();
  }
}

uint64_t DequeElementCast::get_item_num(
    const Specif::SigT<DequeElementCast::Nonterm, crane::obj> &e) {
  const auto &[x, v] = e;
  switch (x) {
  case Nonterm::NT_ITEM: {
    auto &&_sv0 = crane::any_cast<DequeElementCast::Val>(v);
    if (std::holds_alternative<DequeElementCast::Val::VNum>(_sv0.v())) {
      const auto &[x0] = std::get<DequeElementCast::Val::VNum>(_sv0.v());
      return x0;
    } else {
      const auto &[x0] = std::get<DequeElementCast::Val::VStr>(_sv0.v());
      return x0 + 100;
    }
    break;
  }
  case Nonterm::NT_ITEMS: {
    return 0;
  }
  default:
    std::unreachable();
  }
}
} // namespace DequeElementCast
