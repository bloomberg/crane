#include "self_comparison_mapped_werror.h"

bool SelfComparisonMappedWerror::z_ge_self(int64_t) { return true; }

bool SelfComparisonMappedWerror::z_gt_self(int64_t) { return false; }

bool SelfComparisonMappedWerror::i_eq_self(int64_t) { return true; }

bool SelfComparisonMappedWerror::i_le_self(int64_t _x) { return i_eq_self(_x); }

bool SelfComparisonMappedWerror::i_lt_self(int64_t) { return false; }
