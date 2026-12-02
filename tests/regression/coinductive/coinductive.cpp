#include "coinductive.h"

Coinductive::stream Coinductive::zeros() {
  return stream::lazy_(
      []() -> Coinductive::stream::Cons { return {UINT64_C(0), zeros()}; });
}

Coinductive::stream Coinductive::count_from(uint64_t n) {
  return stream::lazy_([=]() mutable -> Coinductive::stream::Cons {
    return {n, count_from(n + 1)};
  });
}

uint64_t Coinductive::hd(const Coinductive::stream &s) {
  const auto &[x, _] = std::get<Coinductive::stream::Cons>(s.v());
  return x;
}

Coinductive::stream Coinductive::tl(const Coinductive::stream &s) {
  const auto &[_, xs] = std::get<Coinductive::stream::Cons>(s.v());
  return xs;
}

Coinductive::stream Coinductive::smap(const crane::fn<uint64_t(uint64_t)> &f,
                                      const Coinductive::stream &s) {
  const auto &[x, xs] = std::get<Coinductive::stream::Cons>(s.v());
  return stream::lazy_([=, f = f]() mutable -> Coinductive::stream::Cons {
    return {f(x), smap(f, xs)};
  });
}

Coinductive::stream Coinductive::interleave(const Coinductive::stream &s1,
                                            const Coinductive::stream &s2) {
  const auto &[x, xs] = std::get<Coinductive::stream::Cons>(s1.v());
  return stream::lazy_([=]() mutable -> Coinductive::stream::Cons {
    return {x, interleave(s2, xs)};
  });
}

Coinductive::tree Coinductive::infinite_tree(uint64_t n) {
  return tree::lazy_([=]() mutable -> Coinductive::tree::Node {
    return {n, infinite_tree(n + 1), infinite_tree(n + 2)};
  });
}
