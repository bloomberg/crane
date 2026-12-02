#include "implicit_args.h"

uint64_t ImplicitArgs::add_one(uint64_t m) { return 1 + m; }

uint64_t ImplicitArgs::double_nat(uint64_t n) { return n + n; }

uint64_t ImplicitArgs::add_implicit(uint64_t n, uint64_t m) { return n + m; }

uint64_t ImplicitArgs::scale(uint64_t n, uint64_t m) { return n * m; }

uint64_t ImplicitArgs::combine(uint64_t a, uint64_t b, uint64_t x) {
  return a + (b + x);
}

uint64_t ImplicitArgs::with_base(uint64_t n, uint64_t m) { return n + m; }

uint64_t ImplicitArgs::from_zero(uint64_t offset) {
  return with_base(0, offset);
}

uint64_t ImplicitArgs::from_ten(uint64_t offset) {
  return with_base(10, offset);
}

uint64_t ImplicitArgs::sum_with_init(uint64_t init,
                                     const ImplicitArgs::mylist<uint64_t> &l) {
  if (std::holds_alternative<ImplicitArgs::mylist<uint64_t>::Mynil>(l.v())) {
    return init;
  } else {
    const auto &[x, rest] =
        std::get<ImplicitArgs::mylist<uint64_t>::Mycons>(l.v());
    return x + sum_with_init(init, *rest);
  }
}

uint64_t ImplicitArgs::nested_implicits(uint64_t a, uint64_t b, uint64_t c) {
  return combine(a, b, c);
}

uint64_t ImplicitArgs::choose_branch(bool flag, uint64_t t, uint64_t f) {
  if (flag) {
    return t;
  }
  return f;
}
