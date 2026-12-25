#include "NestedTypeScope.h"

#include "Datatypes.h"

namespace NestedTypeScope {
const RM::Rule my_rule2 = Datatypes::Prod<Tags::Tag_, Datatypes::Nat>::pair(
    Tags::Tag_::BAZ,
    Datatypes::Nat::s(
        Datatypes::Nat::s(Datatypes::Nat::s(Datatypes::Nat::s(Datatypes::Nat::s(
            Datatypes::Nat::s(Datatypes::Nat::s(Datatypes::Nat::o()))))))));

Tags::Tag get_tag(const RM::Rule &p) { return p.fst(); }

const Tags::Tag test_tag = get_tag(my_rule);
} // namespace NestedTypeScope
