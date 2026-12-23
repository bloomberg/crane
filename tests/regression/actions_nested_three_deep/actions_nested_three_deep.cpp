#include "actions_nested_three_deep.h"

uint64_t ActionsNestedThreeDeep::t() {
  crane::fn<crane::fn<uint64_t()>()> b =
      pick<crane::fn<crane::fn<crane::fn<uint64_t()>()>()>>(
          false,
          []() {
            return []() {
              return []() { return UINT64_C(5); };
            };
          },
          []() {
            return []() {
              return []() { return UINT64_C(2); };
            };
          })();
  crane::fn<uint64_t()> a = b();
  return a();
}

uint64_t ActionsNestedThreeDeep::t_choice(bool c) {
  crane::fn<crane::fn<uint64_t()>()> b =
      c ? crane::fn<crane::fn<uint64_t()>()>([]() {
        return []() { return UINT64_C(5); };
      }) : crane::fn<crane::fn<uint64_t()>()>([]() {
        return []() { return UINT64_C(6); };
      });
  crane::fn<uint64_t()> a = b();
  return a();
}
