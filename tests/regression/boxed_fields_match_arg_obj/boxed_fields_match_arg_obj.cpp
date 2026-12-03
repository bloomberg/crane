#include "boxed_fields_match_arg_obj.h"

uint64_t BoxedFieldsMatchArgObj::count(uint64_t n) {
  return [&]() {
    auto go = [&](const List<std::string> &l,
                  List<std::optional<uint64_t>> acc)
        -> List<std::optional<uint64_t>> {
      const List<std::string> *cur_l = &l;
      while (const auto *c =
                 std::get_if<List<std::string>::Cons>(&cur_l->v())) {
        const auto &[_, r] = *c;
        cur_l = r.get();
      }
      return acc;
    };
    return go(
        List<std::string>::cons("a", List<std::string>::nil()), [&]()
            -> List<std::optional<uint64_t>> {
              return n == 0
                  ? List<std::optional<uint64_t>>::nil()
                  : List<std::optional<uint64_t>>::cons(
                        std::optional<uint64_t>(),
                        List<std::optional<uint64_t>>::nil());
            }());
  }().length();
}
