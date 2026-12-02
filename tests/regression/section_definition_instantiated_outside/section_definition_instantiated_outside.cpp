#include "section_definition_instantiated_outside.h"



Nat SectionDefinitionInstantiatedOutside::eqb0(const Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>& d){
return d.template inner_eqb<ParamsV<natIPtr>>();}

