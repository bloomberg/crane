#include "poly_sum_payload_obj.h"

unsigned int Ascii0::N_of_digits(const List<bool> &l) {
  if (std::holds_alternative<List<bool>::Nil>(l.v())) {
    return 0;
  } else {
    const auto &[b, l_] = std::get<List<bool>::Cons>(l.v());
    return (b ? 1u : 0u) + 2 * N_of_digits(*l_);
  }
}

unsigned int Ascii0::N_of_ascii(const Ascii &a) {
  const auto &[a0, a1, a2, a3, a4, a5, a6, a7] = a;
  return N_of_digits(List<bool>::cons(
      a0,
      List<bool>::cons(
          a1,
          List<bool>::cons(
              a2,
              List<bool>::cons(
                  a3, List<bool>::cons(
                          a4, List<bool>::cons(
                                  a5, List<bool>::cons(
                                          a6, List<bool>::cons(
                                                  a7,
                                                  List<bool>::nil())))))))));
}

uint64_t Ascii0::nat_of_ascii(const Ascii &a) {
  return static_cast<uint64_t>(N_of_ascii(a));
}
