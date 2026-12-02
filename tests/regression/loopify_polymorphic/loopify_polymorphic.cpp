#include "loopify_polymorphic.h"

uint64_t LoopifyPolymorphic::nat_length(const List<uint64_t> &l) {
  return poly_length<uint64_t>(l);
}

List<uint64_t> LoopifyPolymorphic::nat_reverse(const List<uint64_t> &l) {
  return poly_reverse<uint64_t>(l);
}

List<uint64_t> LoopifyPolymorphic::nat_append(const List<uint64_t> &l1,
                                              List<uint64_t> l2) {
  return poly_append<uint64_t>(l1, std::move(l2));
}

std::optional<uint64_t> LoopifyPolymorphic::nat_last(const List<uint64_t> &l) {
  return poly_last<uint64_t>(l);
}

List<uint64_t> LoopifyPolymorphic::nat_take(uint64_t n,
                                            const List<uint64_t> &l) {
  return poly_take<uint64_t>(n, l);
}

List<uint64_t> LoopifyPolymorphic::nat_drop(uint64_t n,
                                            const List<uint64_t> &l) {
  return poly_drop<uint64_t>(n, l);
}

std::optional<uint64_t> LoopifyPolymorphic::nat_nth(uint64_t n,
                                                    const List<uint64_t> &l) {
  return poly_nth<uint64_t>(n, l);
}

bool LoopifyPolymorphic::nat_eq(uint64_t n, uint64_t m) { return n == m; }

bool LoopifyPolymorphic::is_even(uint64_t x) { return x % 2 == 0; }

bool LoopifyPolymorphic::nat_member(uint64_t x, const List<uint64_t> &l) {
  return poly_member<uint64_t>(nat_eq, x, l);
}

List<uint64_t> LoopifyPolymorphic::nat_replicate(uint64_t n, uint64_t x) {
  return poly_replicate<uint64_t>(n, x);
}
