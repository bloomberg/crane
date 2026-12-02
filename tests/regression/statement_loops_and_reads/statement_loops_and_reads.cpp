#include "statement_loops_and_reads.h"

uint64_t count_then_read(uint64_t n) {
  uint64_t r = 0;
  // Tail recursion as a loop.
  while (n != 0) {
    uint64_t x = r;
    r = x + 1;
    --n;
  }
  uint64_t x = r;
  return x + x;
}

uint64_t nested_counts(uint64_t n, uint64_t m) {
  uint64_t r = 0;
  // Tail recursion as a loop.
  while (n != 0) {
    {
      // Tail recursion as a loop.
      uint64_t cur_j = m;
      while (cur_j != 0) {
        ++r;
        --cur_j;
      }
    }
    --n;
  }
  return r;
}

uint64_t total(const tally *r) {
  const tally &c = *r;
  return c.hits + c.seen.length();
}

uint64_t total_then_reset(tally *r) {
  tally c = *r;
  *r = tally{UINT64_C(10), List<uint64_t>::nil()};
  const tally &c_ = *r;
  return c.hits + c.seen.length() + c_.hits;
}

std::pair<uint64_t, uint64_t> read_fields() {
  tally r0 =
      tally{UINT64_C(3),
            List<uint64_t>::cons(
                UINT64_C(1),
                List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil()))};
  uint64_t a = total(&r0);
  uint64_t b = total_then_reset(&r0);
  return std::make_pair(a, b);
}

uint64_t StatementLoopsAndReads::count_then_read(uint64_t n) {
  return ::count_then_read(n);
}

uint64_t StatementLoopsAndReads::nested_counts(uint64_t n, uint64_t m) {
  return ::nested_counts(n, m);
}
