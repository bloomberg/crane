#include "function_instance_hd_argument_curried.h"

bool FunctionInstanceHdArgumentCurried::g(bool b, uint64_t f) {
  return ap<crane::fn<bool(uint64_t)>>(
      [=](uint64_t) { return b; },
      1,
      ap<crane::fn<crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>>(
          [](crane::fn<bool(uint64_t)> y) { return y; },
          1,
          List<crane::fn<crane::fn<
              crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>(
              crane::fn<crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>)>>::cons(
              [](
                  crane::fn<
                      crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)> y) {
                return y;
              },
              List<crane::fn<crane::fn<
                  crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>(
                  crane::fn<
                      crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>)>>::nil())
              .hd([](crane::fn<
                  crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)> y) {
                return y;
              })))(f);
}
