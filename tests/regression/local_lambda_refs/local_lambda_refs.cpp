#include "local_lambda_refs.h"

uint64_t bump_twice() {
  uint64_t r = 0;
  auto bump = [&](uint64_t k) -> void {
    // Tail recursion as a loop.
    while (k != 0) {
      ++r;
      --k;
    }
    return;
  };
  bump(UINT64_C(3));
  bump(UINT64_C(4));
  return r;
}

std::pair<uint64_t, uint64_t> bump_each() {
  uint64_t r = 0;
  uint64_t s = 10;
  auto bump = [](uint64_t k, uint64_t *x_view) -> void {
    // Tail recursion as a loop.
    while (k != 0) {
      uint64_t v = *x_view;
      *x_view = v + 1;
      --k;
    }
    return;
  };
  bump(UINT64_C(3), &r);
  bump(UINT64_C(4), &s);
  return std::make_pair(r, s);
}

std::pair<List<uint64_t>, List<uint64_t>> fill_each() {
  std::vector<uint64_t> a(3uz, UINT64_C(0));
  std::vector<uint64_t> b(2uz, UINT64_C(0));
  auto fill = [](uint64_t i, uint64_t n, std::span<uint64_t> arr_view) -> void {
    // Tail recursion as a loop.
    while (n != 0) {
      arr_view[i] = i + 1;
      --n;
      ++i;
    }
    return;
  };
  fill(UINT64_C(0), UINT64_C(3), a);
  fill(UINT64_C(0), UINT64_C(2), b);
  List<uint64_t> xs = ST::array_to_list<uint64_t>(a);
  return std::make_pair(std::move(xs), ST::array_to_list<uint64_t>(b));
}

uint64_t LocalLambdaRefs::nth(uint64_t n, const List<uint64_t> &l,
                              uint64_t default_) {
  // Tail recursion as a loop.
  const List<uint64_t> *cur_l = &l;
  while (n != 0) {
    uint64_t m = n - 1;
    if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
      return default_;
    } else {
      const auto &[_, l_] = std::get<List<uint64_t>::Cons>(cur_l->v());
      cur_l = l_.get();
      n = m;
    }
  }
  if (std::holds_alternative<List<uint64_t>::Nil>(cur_l->v())) {
    return default_;
  } else {
    const auto &[x, _] = std::get<List<uint64_t>::Cons>(cur_l->v());
    return x;
  }
}
