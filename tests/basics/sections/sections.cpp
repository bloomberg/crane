#include "sections.h"

uint64_t Sections::add_n(uint64_t n, uint64_t m) { return n + m; }

uint64_t Sections::mul_n(uint64_t n, uint64_t m) { return n * m; }

uint64_t Sections::add_five(uint64_t m) { return add_n(5, m); }

uint64_t Sections::mul_three(uint64_t m) { return mul_n(3, m); }

uint64_t Sections::sum_ab(uint64_t n, uint64_t m) { return n + m; }

uint64_t Sections::prod_ab(uint64_t n, uint64_t m) { return n * m; }

uint64_t Sections::use_inner(uint64_t a) { return sum_ab(a, 3); }
