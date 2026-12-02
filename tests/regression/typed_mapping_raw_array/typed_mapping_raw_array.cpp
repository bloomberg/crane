#include "typed_mapping_raw_array.h"

uint64_t TypedMappingRawArray::get_cell(std::vector<uint64_t> *a, uint64_t i) {
  return (*a)[i];
}

std::vector<uint64_t> *TypedMappingRawArray::set_cell(std::vector<uint64_t> *a,
                                                      uint64_t i, uint64_t x) {
  return raw_support::set(a, i, x);
}

std::vector<uint64_t> *
TypedMappingRawArray::set_middle(std::vector<uint64_t> *a, uint64_t i) {
  return set_cell(a, i, i + 1);
}

uint64_t TypedMappingRawArray::set_outer(std::vector<uint64_t> *a) {
  return get_cell(set_middle(a, 1), 1);
}

uint64_t TypedMappingRawArray::reseat_cell(std::vector<uint64_t> *&a,
                                           uint64_t n) {
  return (*raw_support::reseat(a, n))[0];
}

bool TypedMappingRawArray::flip_cell(std::vector<bool> *a, uint64_t i) {
  return (*raw_support::set(a, i, !((*a)[i])))[i];
}

std::pair<uint64_t, uint64_t> TypedMappingRawArray::run_nat(uint64_t n) {
  std::vector<uint64_t> *a = raw_support::make<uint64_t>(n, UINT64_C(0));
  uint64_t w = set_outer(a);
  return std::make_pair(w, reseat_cell(a, 5));
}

bool TypedMappingRawArray::run_bool(uint64_t n) {
  return flip_cell(raw_support::make<bool>(n, false), 0);
}
