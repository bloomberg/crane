#include "unread_param_captured.h"

String UnreadParamCaptured::op(const String &u, const String &) {
  return List<Ascii>::cons(
      Ascii::ascii0(true, false, false, false, false, true, true, false),
      List<Ascii>::cons(
          Ascii::ascii0(false, true, false, false, false, true, true, false),
          List<Ascii>::nil()))
      .template fold_left<String>(
          [=, u = u](String, Ascii) {
            auto go = [&](const List<std::optional<uint64_t>> &l,
                          const String &) -> String {
              const List<std::optional<uint64_t>> *cur_l = &l;
              while (const auto *c =
                         std::get_if<List<std::optional<uint64_t>>::Cons>(
                             &cur_l->v())) {
                const auto &[_, rest] = *c;
                cur_l = rest.get();
              }
              return u;
            };
            return go(List<std::optional<uint64_t>>::nil(), u);
          },
          String::string0(
              Ascii::ascii0(false, false, false, true, true, true, true, false),
              String::emptystring()));
}
