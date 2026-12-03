#include "global_indexed_value_type.h"

List<List<uint64_t>> Programs::lists_concrete(uint64_t n) {
  std::vector<List<uint64_t>> arr(n, List<uint64_t>::nil());
  arr[0] = List<uint64_t>::cons(7, List<uint64_t>::nil());
  return ST::array_to_list<List<uint64_t>>(arr);
}

List<List<uint64_t>> Programs::via_notation(uint64_t n) {
  return lists_notation<uint64_t>(n, 1, 2);
}

List<List<uint64_t>> Programs::via_definition(uint64_t n) {
  return lists_definition<uint64_t>(n, 3, 4);
}

uint64_t Programs::number() { return number_definition<uint64_t>(9); }

List<List<uint64_t>> GlobalIndexedValueType::lists_concrete(uint64_t n) {
  return Programs::lists_concrete(n);
}

List<List<uint64_t>> GlobalIndexedValueType::via_notation(uint64_t n) {
  return Programs::via_notation(n);
}

List<List<uint64_t>> GlobalIndexedValueType::via_definition(uint64_t n) {
  return Programs::via_definition(n);
}

uint64_t GlobalIndexedValueType::number() { return Programs::number(); }
