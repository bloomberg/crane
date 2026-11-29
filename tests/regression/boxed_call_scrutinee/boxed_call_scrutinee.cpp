#include "boxed_call_scrutinee.h"

BoxedCallScrutinee::sel BoxedCallScrutinee::make(bool b, uint64_t n) {
  if (b) {
    return List<crane::obj>::cons(
        n, List<crane::obj>::cons(n + UINT64_C(1), List<crane::obj>::nil()));
  } else {
    return pt{n, n * UINT64_C(2)};
  }
}

uint64_t BoxedCallScrutinee::py_of(uint64_t n) {
  return crane::any_cast<BoxedCallScrutinee::pt>(make(false, n)).py;
}

uint64_t BoxedCallScrutinee::len_of(uint64_t n) {
  return List<uint64_t>(crane::any_cast<List<crane::obj>>(make(true,
                                                               n)))
             .length();
}

uint64_t BoxedCallScrutinee::matched_pt(uint64_t n) {
  auto _cs = crane::any_cast<BoxedCallScrutinee::pt>(make(false, n));
  uint64_t a = std::move(_cs).px;
  uint64_t b = std::move(_cs).py;
  return a + b;
}
