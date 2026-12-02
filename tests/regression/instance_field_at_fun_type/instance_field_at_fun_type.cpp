#include "instance_field_at_fun_type.h"

Nat InstanceFieldAtFunType::ex(const Nat &x) { return df::d()(x); }
