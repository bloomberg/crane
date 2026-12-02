#include "NestedTypeScope.h"

#include "Datatypes.h"

namespace NestedTypeScope {
Tags::Tag get_tag(const RM::Rule &p) { return p.fst(); }
} // namespace NestedTypeScope
