#include "itree_bind_binder_at_named_decl.h"



std::shared_ptr<ITree<Sum<Nat, Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>>>> ItreeBindBinderAtNamedDecl::runM(){
return runS<ParamsV<natIPtr>>();}Nat ItreeBindBinderAtNamedDecl::to_natM(const Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>& d){
return d.template to_nat<ParamsV<natIPtr>>();}std::shared_ptr<ITree<Nat>> ItreeBindBinderAtNamedDecl::check(){
return itree_bind(runM(), [](const Sum<Nat, Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>>& r) {
return itree_ret([&]() {
if (std::holds_alternative<Sum<Nat, Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>>::Inl>(r.v())) {
const auto& [e] = std::get<Sum<Nat, Dval<ParamsV<natIPtr>::PTR::ptr, ParamsV<natIPtr>::IPTR::iptr>>::Inl>(r.v());
return e;
} else {
const auto& [dv] = std::get<Sum<Nat, Dval<ParamsV<natIPtr>::PTR::ptr,
ParamsV<natIPtr>::IPTR::iptr>>::Inr>(r.v());
return to_natM(dv);
}
}());
});}

