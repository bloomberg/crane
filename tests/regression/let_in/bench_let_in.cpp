#include "bench_let_in.h"

uint64_t BenchLetIn::swap_snd(uint64_t a, uint64_t b) {
  BenchLetIn::pair<uint64_t, uint64_t> p =
      pair<uint64_t, uint64_t>::pair0(a, b);
  const auto &[_, y] = p;
  return std::move(y);
}

uint64_t BenchLetIn::add_via_pair(uint64_t a, uint64_t b) {
  BenchLetIn::pair<uint64_t, uint64_t> p =
      pair<uint64_t, uint64_t>::pair0(a, b);
  const auto &[x, y] = p;
  return x + y;
}

uint64_t BenchLetIn::nested_swap(uint64_t a, uint64_t b, uint64_t c,
                                 uint64_t d) {
  BenchLetIn::pair<uint64_t, uint64_t> p1 =
      pair<uint64_t, uint64_t>::pair0(a, b);
  BenchLetIn::pair<uint64_t, uint64_t> p2 =
      pair<uint64_t, uint64_t>::pair0(c, d);
  const auto &[x, _] = p1;
  const auto &[_, w] = p2;
  return x + w;
}

uint64_t BenchLetIn::sum_via_pairs(uint64_t n) {
  if (n == 0) {
    return 0;
  }
  uint64_t m = n - 1;
  BenchLetIn::pair<uint64_t, uint64_t> p =
      pair<uint64_t, uint64_t>::pair0(n, m);
  const auto &[x, y] = p;
  return x + sum_via_pairs(std::move(y));
}

uint64_t BenchLetIn::mid3(uint64_t a, uint64_t b, uint64_t c) {
  BenchLetIn::triple<uint64_t, uint64_t, uint64_t> t =
      triple<uint64_t, uint64_t, uint64_t>::triple0(a, b, c);
  const auto &[_, y, _] = t;
  return std::move(y);
}

uint64_t BenchLetIn::sum3(uint64_t a, uint64_t b, uint64_t c) {
  BenchLetIn::triple<uint64_t, uint64_t, uint64_t> t =
      triple<uint64_t, uint64_t, uint64_t>::triple0(a, b, c);
  const auto &[x, y, z] = t;
  return x + (y + z);
}

uint64_t BenchLetIn::chain_pairs(uint64_t a, uint64_t b, uint64_t c) {
  BenchLetIn::pair<uint64_t, uint64_t> p1 =
      pair<uint64_t, uint64_t>::pair0(a, b);
  const auto &[x, _] = p1;
  BenchLetIn::pair<uint64_t, uint64_t> p2 =
      pair<uint64_t, uint64_t>::pair0(std::move(x), c);
  const auto &[u, v] = p2;
  return u + v;
}
