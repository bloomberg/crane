#include "global_indexed_value_type.h"

List<List<uint64_t>> Programs::lists_concrete(uint64_t n) {
  std::vector<List<uint64_t>> arr(static_cast<std::size_t>(n),
                                  List<uint64_t>::nil());
  arr[UINT64_C(0)] = List<uint64_t>::cons(UINT64_C(7), List<uint64_t>::nil());
  return ST::template array_to_list<void, List<uint64_t>>(arr);
}

List<List<uint64_t>> Programs::via_notation(uint64_t n) {
  return lists_notation<uint64_t>(n, UINT64_C(1), UINT64_C(2));
}

List<List<uint64_t>> Programs::via_definition(uint64_t n) {
  return lists_definition<uint64_t>(n, UINT64_C(3), UINT64_C(4));
}

uint64_t Programs::number() { return number_definition<uint64_t>(UINT64_C(9)); }

List<List<uint64_t>> GlobalIndexedValueType::lists_concrete(uint64_t x0_) {
  return Programs::lists_concrete(x0_);
}

List<List<uint64_t>> GlobalIndexedValueType::via_notation(uint64_t x0_) {
  return Programs::via_notation(x0_);
}

List<List<uint64_t>> GlobalIndexedValueType::via_definition(uint64_t x0_) {
  return Programs::via_definition(x0_);
}

uint64_t GlobalIndexedValueType::number() { return Programs::number(); }
