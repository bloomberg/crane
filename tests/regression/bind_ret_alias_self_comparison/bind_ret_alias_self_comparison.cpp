#include "bind_ret_alias_self_comparison.h"

uint64_t BindRetAliasSelfComparison::f(uint64_t) { return 1; }

uint64_t BindRetAliasSelfComparison::t() { return f(3); }
