#include "eta_partial_app_wrong_argument.h"

bool EtaPartialAppWrongArgument::z(const List<uint64_t> &l,
                                   const List<uint64_t> &m, uint64_t x) {
  if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
    return true;
  }
  const auto &[_, r] = std::get<List<uint64_t>::Cons>(l.v());
  const List<uint64_t> &r_value = *r;
  if (std::holds_alternative<List<uint64_t>::Nil>(m.v())) {
    return true;
  }
  const auto &[y, s] = std::get<List<uint64_t>::Cons>(m.v());
  const List<uint64_t> &s_value = *s;
  const List<bool> &k = List<bool>::nil();
  const crane::fn<bool(uint64_t)> &_x1 =
      [=, r_value = r_value, s_value = s_value](uint64_t _x0) -> bool {
        return z(r_value, s_value, _x0);
      };
  const List<bool> *cur_k = &k;
  while (const auto *c = std::get_if<List<bool>::Cons>(&cur_k->v())) {
    const auto &[_, rest] = *c;
    cur_k = rest.get();
  }
  crane::fn<bool(uint64_t)> cf = [](uint64_t) { return false; };
  crane::fn<uint64_t(uint64_t)> cg = [=](uint64_t) { return y; };
  return cf(cg(x));
}
