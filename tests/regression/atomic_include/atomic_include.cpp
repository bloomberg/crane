#include "atomic_include.h"



uint64_t AtomicInclude::size(const AtomicInclude::tree& t){
if (crane::holds_alternative<AtomicInclude::tree::Leaf>(t.v())) {
return 1;
} else {
const auto& [l, r] = crane::get<AtomicInclude::tree::Node>(t.v());
return size(*l) + size(*r);
}}

