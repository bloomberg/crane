#include "itree_ret_answers_function_in_list.h"

uint64_t ItreeRetAnswersFunctionInList::t() {
  crane::fn<uint64_t(uint64_t)> f = chain<crane::fn<uint64_t(uint64_t)>>(
      List<crane::fn<
          crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>::cons(
          [](crane::fn<uint64_t(uint64_t)>) {
            std::cout << "a";
            return [](uint64_t n) { return n + 1; };
          },
          List<crane::fn<
              crane::fn<uint64_t(uint64_t)>(crane::fn<uint64_t(uint64_t)>)>>::nil()),
      [](uint64_t n) { return n; });
  return f(UINT64_C(3));
}
