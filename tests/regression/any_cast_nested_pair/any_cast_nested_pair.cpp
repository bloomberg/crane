#include "any_cast_nested_pair.h"

uint64_t AnyCastNestedPair::apply_pred(const std::pair<
    AnyCastNestedPair::SemVal,
    std::pair<AnyCastNestedPair::SemVal, std::monostate>> &input) {
  const auto &[v1, rest] = input;
  const auto &[v2, _] = rest;
  return (crane::any_cast<uint64_t>(v1)) + (crane::any_cast<uint64_t>(v2));
}

uint64_t AnyCastNestedPair::test_pred(uint64_t a, uint64_t b) {
  return apply_pred(std::make_pair(
      crane::obj(a), std::make_pair(crane::obj(b), std::monostate{})));
}
