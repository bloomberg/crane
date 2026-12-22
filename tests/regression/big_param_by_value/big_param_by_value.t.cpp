#include "big_param_by_value.h"
#include <type_traits>

// env must be taken by const reference: walk never consumes it.
static_assert(std::is_same_v<decltype(&Tree::walk),
                             List<uint64_t> (Tree::*)(List<uint64_t>, const big &) const>,
              "walk takes the large env by value");

int main() { return count(100) == 101 ? 0 : 1; }
