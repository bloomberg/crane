#include "bool_negation_self_werror.h"

bool BoolNegationSelfWerror::f(bool) { return true; }

bool BoolNegationSelfWerror::g(bool) { return false; }

bool BoolNegationSelfWerror::f_(bool _x) { return f(_x); }

bool BoolNegationSelfWerror::g_(bool _x) { return g(_x); }
