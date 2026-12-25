#include "DequeActionMismatch.h"
#include <variant>

#include "Specif.h"

namespace DequeActionMismatch {
Specif::SigT<Tag, sem_ty>
apply_action(const Specif::SigT<Tag, crane::fn<crane::obj(crane::obj)>> &a,
             const Specif::SigT<Tag, sem_ty> &v) {
  const auto &[x, f] = a;
  switch (x) {
  case Tag::TAGLIST: {
    const auto &[x0, xs] = v;
    switch (x0) {
    case Tag::TAGLIST: {
      return Specif::SigT<Tag, sem_ty>::existt(Tag::TAGLIST,
                                               crane_call_erased(f, xs));
    }
    case Tag::TAGNAT: {
      return v;
    }
    default:
      std::unreachable();
    }
    break;
  }
  case Tag::TAGNAT: {
    const auto &[x0, n] = v;
    switch (x0) {
    case Tag::TAGLIST: {
      return v;
    }
    case Tag::TAGNAT: {
      return Specif::SigT<Tag, sem_ty>::existt(Tag::TAGNAT,
                                               crane_call_erased(f, n));
    }
    default:
      std::unreachable();
    }
    break;
  }
  default:
    std::unreachable();
  }
}

uint64_t get_length(const Specif::SigT<Tag, sem_ty> &v) {
  const auto &[x, ps] = v;
  switch (x) {
  case Tag::TAGLIST: {
    return static_cast<uint64_t>(crane::any_cast<std::deque<crane::obj>>(ps)
                                     .size());
  }
  case Tag::TAGNAT: {
    return 0;
  }
  default:
    std::unreachable();
  }
}

uint64_t get_first(const Specif::SigT<Tag, sem_ty> &v) {
  const auto &[x0, s] = v;
  switch (x0) {
  case Tag::TAGLIST: {
    auto _cs = crane::any_cast<std::deque<crane::obj>>(s);
    if (_cs.empty()) {
      return 0;
    } else {
      const auto &p = _cs.front();
      std::deque<crane::obj> _x =
          std::deque<crane::obj>(_cs.begin() + 1, _cs.end());
      const auto &[x, _] =
          crane::any_cast<std::pair<crane::obj, crane::obj>>(p);
      return crane::any_cast<uint64_t>(x);
    }
    break;
  }
  case Tag::TAGNAT: {
    return 0;
  }
  default:
    std::unreachable();
  }
}

const uint64_t test_length = get_length(chain);
const uint64_t test_first = get_first(chain);
} // namespace DequeActionMismatch
