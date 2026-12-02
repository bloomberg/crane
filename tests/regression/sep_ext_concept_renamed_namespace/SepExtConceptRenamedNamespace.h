#pragma once
/// @file

#include "Datatypes.h"
#include "Foo.h"

namespace SepExtConceptRenamedNamespace {
template <Foo_::Foo FooI> Datatypes::Nat use_it() { return FooI::foo_val(); }
} // namespace SepExtConceptRenamedNamespace
