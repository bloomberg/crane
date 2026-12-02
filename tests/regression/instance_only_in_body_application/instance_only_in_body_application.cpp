#include "instance_only_in_body_application.h"



Nat InstanceOnlyInBodyApplication::check(){
Sum<Nat, Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>> r = runS<ParamsV<natIPtr>>(Nat::o());
if (std::holds_alternative<Sum<Nat, Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>>::Inl>(r.v_mut())) {
auto& [e] = std::get<Sum<Nat, Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>>::Inl>(r.v_mut());
return std::move(e);
} else {
auto& [dv] = std::get<Sum<Nat, Dval<ParamsV<natIPtr>::PTR::ptr,
ParamsV<natIPtr>::IPTR::iptr>>::Inr>(r.v_mut());
return dv.template to_nat<ParamsV<natIPtr>>();
}}

