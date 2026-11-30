#pragma once
/// @file

#include "Datatypes.h"
#include "Foo.h"

namespace SepExtConceptRenamedNamespace {
/// @tparam _tcI0 instance of class Foo
template <Foo_::Foo _tcI0> Datatypes::Nat use_it() { return _tcI0::foo_val(); }
} // namespace SepExtConceptRenamedNamespace
