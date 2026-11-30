#include "dep_return_any_cast.h"

crane::obj DepReturnAnyCast::dep(bool b) {
  if (b) {
    return UINT64_C(7);
  }
  return List<crane::obj>::cons(
      UINT64_C(1), List<crane::obj>::cons(
                       UINT64_C(2), List<crane::obj>::cons(
                                        UINT64_C(3), List<crane::obj>::nil())));
}

uint64_t DepReturnAnyCast::run(uint64_t k) {
  return crane::any_cast<uint64_t>(dep(true)) + List<uint64_t>(crane::any_cast<
                                                    List<crane::obj>>(
                                                    dep(false)))
                                                    .length() +
         k;
}
