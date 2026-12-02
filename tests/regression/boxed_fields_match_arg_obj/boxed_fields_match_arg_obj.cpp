#include "boxed_fields_match_arg_obj.h"

uint64_t BoxedFieldsMatchArgObj::count(uint64_t n) {
  return [&]() {
    auto go =
        [](const List<std::string> &l,
           List<std::optional<uint64_t>> acc) -> List<std::optional<uint64_t>> {
          // Tail recursion as a loop.
          const List<std::string> *cur_l = &l;
          while (true) {
            if (std::holds_alternative<List<std::string>::Nil>(cur_l->v())) {
              return acc;
            } else {
              const auto &[_, r] =
                  std::get<List<std::string>::Cons>(cur_l->v());
              cur_l = r.get();
            }
          }
        };
    return go(List<std::string>::cons("a", List<std::string>::nil()), [&]()
                  -> List<std::optional<uint64_t>> {
                    return n == 0
                        ? List<std::optional<uint64_t>>::nil()
                        : List<std::optional<uint64_t>>::cons(
                              std::optional<uint64_t>(),
                              List<std::optional<uint64_t>>::nil());
                  }());
  }().length();
}
