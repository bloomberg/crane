#include "page_address.h"

uint64_t PageAddress::addr12_of_nat(uint64_t n) { return n % 4096; }

uint64_t PageAddress::page_of(uint64_t p) { return addr12_of_nat(p) / 256; }

uint64_t PageAddress::page_base(uint64_t p) { return page_of(p) * 256; }

uint64_t PageAddress::branch_target(uint64_t pc, uint64_t off) {
  return page_base(addr12_of_nat(pc + 2)) + off % 256;
}
