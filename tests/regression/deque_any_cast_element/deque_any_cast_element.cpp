#include "deque_any_cast_element.h"

SigT<Tag, output_ty>
apply_entry(const SigT<Tag, crane::fn<crane::obj(crane::obj)>> &e) {
  const auto &[x, f] = e;
  switch (x) {
  case Tag::TAGA: {
    return SigT<Tag, output_ty>::existt(
        Tag::TAGA, f(std::make_pair(
                       crane::obj(UINT64_C(10)),
                       crane::obj(std::make_pair(
                           crane::obj([](auto _a0, auto _a1) {
                             _a1.push_front(_a0);
                             return _a1;
                           }(std::make_pair(crane::obj(UINT64_C(1)),
                                            crane::obj(UINT64_C(2))),
                             [](auto _a0, auto _a1) {
                               _a1.push_front(_a0);
                               return _a1;
                             }(std::make_pair(crane::obj(UINT64_C(3)),
                                              crane::obj(UINT64_C(4))),
                               std::deque<crane::obj>{}))),
                           crane::obj(UINT64_C(20)))))));
  }
  case Tag::TAGB: {
    return SigT<Tag, output_ty>::existt(Tag::TAGB, f(UINT64_C(5)));
  }
  default:
    std::unreachable();
  }
}

uint64_t get_length(const SigT<Tag, output_ty> &r) {
  const auto &[x, n] = r;
  switch (x) {
  case Tag::TAGA: {
    return static_cast<uint64_t>(crane::any_cast<std::deque<crane::obj>>(n)
                                     .size());
  }
  case Tag::TAGB: {
    return crane::any_cast<uint64_t>(n);
  }
  default:
    std::unreachable();
  }
}
