#include "SepExtNullaryModparam.h"

namespace SepExtNullaryModparam {
uint64_t NatAsIntLike::add(uint64_t n, uint64_t m) { return n + m; }

bool NatAsIntLike::eqb(uint64_t n, uint64_t m) { return n == m; }
} // namespace SepExtNullaryModparam
