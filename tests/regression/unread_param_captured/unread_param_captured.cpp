#include "unread_param_captured.h"

String UnreadParamCaptured::op(String u, String) {
  return List<Ascii>::cons(
      Ascii::ascii0(true, false, false, false, false, true, true, false),
      List<Ascii>::cons(
          Ascii::ascii0(false, true, false, false, false, true, true, false),
          List<Ascii>::nil()))
             .template fold_left<String>(
      [=, u = std::move(u)](String, Ascii) {
        auto go = [&](const List<std::optional<uint64_t>> &l,
                      const String &) -> String {
          // Tail recursion as a loop.
          const List<std::optional<uint64_t>> *cur_l = &l;
          while (true) {
            if (std::holds_alternative<List<std::optional<uint64_t>>::Nil>(
                    cur_l->v())) {
              return u;
            } else {
              const auto &[_, rest] =
                  std::get<List<std::optional<uint64_t>>::Cons>(cur_l->v());
              cur_l = rest.get();
            }
          }
        };
        return go(List<std::optional<uint64_t>>::nil(), u);
      },
      String::string0(
          Ascii::ascii0(false, false, false, true, true, true, true, false),
          String::emptystring()));
}
