#include "mutual_mod.h"

uint64_t EvenOdd::even_length(const EvenOdd::even_list &e) {
  if (std::holds_alternative<EvenOdd::even_list::ENil>(e.v())) {
    return 0;
  } else {
    const auto &[_, o] = std::get<EvenOdd::even_list::ECons>(e.v());
    return odd_length(*o) + 1;
  }
}

uint64_t EvenOdd::odd_length(const EvenOdd::odd_list &o) {
  const auto &[_, e] = std::get<EvenOdd::odd_list::OCons>(o.v());
  return even_length(*e) + 1;
}
