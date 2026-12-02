#include "erased_dval_in_container.h"



Nat ErasedDvalInContainer::s0(const List<Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>>& l){
return sum_list<ParamsV<natIPtr>>(l);}
std::optional<List<Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>>> ErasedDvalInContainer::w0(const Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>& d){
return d.template wrap<ParamsV<natIPtr>>();}

