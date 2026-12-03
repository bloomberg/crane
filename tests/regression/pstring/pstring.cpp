#include "pstring.h"

std::string PString::nat_to_string(const Nat &n) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return "O";
  }
  const auto &[n_] = std::get<Nat::S>(n.v());
  return ("S" + nat_to_string(*n_)).substr(0, 16777211);
}

int32_t PString::nat_to_int(const Nat &n) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    return 0;
  }
  const auto &[n_] = std::get<Nat::S>(n.v());
  return 1 + nat_to_int(*n_);
}
