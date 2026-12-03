#include "typed_mapping_operations.h"

uint64_t TypedMappingOperations::counted(uint64_t n) {
  return static_cast<std::uint64_t>(static_cast<std::int64_t>(n) +
                                    static_cast<std::int64_t>(UINT64_C(2)));
}

std::int64_t TypedMappingOperations::doubled(std::int64_t c) {
  std::int64_t counter_log1 = ops_support::log_counter(c);
  return counter_log1 + counter_log1;
}

uint64_t TypedMappingOperations::ordered(uint64_t x, uint64_t y) {
  uint64_t tick1 = ops_support::tick(x);
  uint64_t tick2 = ops_support::tick(y);
  return ops_support::combine(tick2, tick1, tick1);
}

uint64_t TypedMappingOperations::skipped(uint64_t x, uint64_t y) {
  ops_support::tick(x);
  uint64_t tick1 = ops_support::tick(y);
  return tick1 + 1;
}

uint64_t TypedMappingOperations::skipped_pure(uint64_t, uint64_t y) {
  return ops_support::tick(y) + 1;
}

uint64_t TypedMappingOperations::size_of(const ops_support::buffer &x) {
  return static_cast<std::uint64_t>(x.items.size());
}

ops_support::buffer TypedMappingOperations::push_one(ops_support::buffer b) {
  return ops_support::push(std::move(b), UINT64_C(1));
}

std::pair<ops_support::buffer, uint64_t>
TypedMappingOperations::push_keep(ops_support::buffer b) {
  return std::make_pair(ops_support::push(b, UINT64_C(1)),
                        static_cast<std::uint64_t>(b.items.size()));
}

ops_support::buffer TypedMappingOperations::checked_one(ops_support::buffer b) {
  return ops_support::push(std::move(b), UINT64_C(1));
}

uint64_t
TypedMappingOperations::poke_twice(const std::shared_ptr<std::int64_t> &c) {
  return static_cast<std::uint64_t>(
      *ops_support::poke(ops_support::poke(c, UINT64_C(1)), UINT64_C(2)));
}

uint64_t TypedMappingOperations::fresh_cell(uint64_t n) {
  return static_cast<std::uint64_t>(
      *std::make_shared<std::int64_t>(static_cast<std::int64_t>(n)));
}

bool TypedMappingOperations::boxed(uint64_t n, bool b) {
  return bool(std::vector<bool>(static_cast<std::size_t>(n), b)[0]);
}
