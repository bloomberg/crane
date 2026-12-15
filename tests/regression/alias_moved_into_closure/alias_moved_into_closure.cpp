#include "alias_moved_into_closure.h"

void out(const std::string &s) { out_impl(s); }

AliasMovedIntoClosure::report AliasMovedIntoClosure::mk(uint64_t n) {
  return report{
      [&]() -> List<std::string> {
        return n == 0
            ? List<std::string>::nil()
            : List<std::string>::cons(
                  "a", List<std::string>::cons("b", List<std::string>::nil()));
      }(),
      "t"};
}

void AliasMovedIntoClosure::outs(const List<std::string> &ls) {
  if (std::holds_alternative<List<std::string>::Nil>(ls.v())) {
    return;
  }
  const auto &[l, tl] = std::get<List<std::string>::Cons>(ls.v());
  out(l);
  outs(*tl);
}

uint64_t AliasMovedIntoClosure::step(bool b, uint64_t n) {
  AliasMovedIntoClosure::report r = mk(n);
  const List<std::string> &res = r.lines;
  const auto &r_tag = r.tag;
  when(b, [=](std::monostate) {
    out(r_tag);
    return std::monostate{};
  });
  outs(res);
  return res.length();
}
