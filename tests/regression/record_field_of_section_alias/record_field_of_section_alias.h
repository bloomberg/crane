#pragma once
/// @file

#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>
#include "crane_fn.h"





using iptr = crane::obj;
using prov = crane::obj;
using ptr = crane::obj;struct Nat;
template <typename A>struct EOU;template <typename I>concept Monad = requires {
                                                       typename I::template m<crane::obj>;
                                                       { I::template ret<crane::obj>(std::declval<crane::obj>()) } -> std::convertible_to<typename I::template m<crane::obj>>;
                                                       { I::template bind<crane::obj, crane::obj>(std::declval<typename I::template m<crane::obj>>(), std::declval<crane::fn<typename I::template m<crane::obj>(crane::obj)>>()) } -> std::convertible_to<typename I::template m<crane::obj>>;
                                                     };template <typename I>concept IPtr = requires {
                                                                              typename I::iptr;
                                                                              { I::from_Z(std::declval<Nat>()) } -> std::convertible_to<EOU<typename I::iptr>>;
                                                                              { I::to_Z(std::declval<typename I::iptr>()) } -> std::convertible_to<Nat>;
                                                                            } && (requires {
                                                                              { I::zero_iptr() } -> std::convertible_to<typename I::iptr>;
                                                                            } || requires {
                                                                              { I::zero_iptr } -> std::convertible_to<typename I::iptr>;
                                                                            });template <typename I>concept Provenance = requires {
                                                                                                      typename I::prov;
                                                                                                    } && (requires {
                                                                                                      { I::nil_prov() } -> std::convertible_to<typename I::prov>;
                                                                                                    } || requires {
                                                                                                      { I::nil_prov } -> std::convertible_to<typename I::prov>;
                                                                                                    });template <typename I>concept Pointer = requires {
                                                                                                                              typename I::ptr;
                                                                                                                            } && (requires {
                                                                                                                              { I::null() } -> std::convertible_to<typename I::ptr>;
                                                                                                                            } || requires {
                                                                                                                              { I::null } -> std::convertible_to<typename I::ptr>;
                                                                                                                            });template <typename I, typename ptr, typename prov>concept PI = requires {
                                                                                                                                                                                   { I::ptr_to_int(std::declval<ptr>()) } -> std::convertible_to<Nat>;
                                                                                                                                                                                   { I::int_to_ptr(std::declval<Nat>(), std::declval<prov>()) } -> std::convertible_to<EOU<ptr>>;
                                                                                                                                                                                 };/// nat is the datatype of natural numbers built from `O` and successor `S`; note that the constructor name is the letter O. Numbers in nat can be denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
struct O {

};
struct S {
std::shared_ptr<Nat> a0;
};
using variant_t = std::variant<O, S>;
private:
  // DATA
variant_t v_;
public:
  // CREATORS
Nat() {}
explicit Nat(O _v) : v_(_v) {}
explicit Nat(S _v) : v_(std::move(_v)) {}
static Nat o() {
return Nat(O{});}
static Nat s(crane::shared_child_slot<Nat> a0) {
return Nat(S{a0.take()});}
  // MANIPULATORS
~Nat() {
// Release the children this node alone owns in a loop, not recursively, so a deep value cannot overflow the stack.
auto _next = [&](variant_t& _v) -> std::shared_ptr<Nat> {
if (auto* _alt = std::get_if<S>(&_v)) {
if (_alt->a0 && _alt->a0.use_count() == 1) {
std::atomic_thread_fence(std::memory_order_acquire);
return std::move(_alt->a0);
}
}
return nullptr;
};
std::shared_ptr<Nat> _cur = _next(v_mut());
while (_cur) {
_cur = _next(_cur->v_mut());
}
}
Nat(const Nat&) = default;
Nat& operator=(const Nat&) = default;
Nat(Nat&&) = default;
Nat& operator=(Nat&&) = default;
inline variant_t& v_mut() {
return v_;}
  // ACCESSORS
const variant_t& v() const {
return v_;}
Nat add(Nat m) const {
// Builds the result front to back: _write points at the empty tail the next cell fills.
std::optional<Nat> _root{};
std::shared_ptr<Nat>* _write = nullptr;
const Nat* cur = this;
while (true) {
auto&& _sv = *cur;
if (std::holds_alternative<Nat::O>(_sv.v())) {
auto _value = std::move(m);
(_write ? *(*_write = std::make_shared<Nat>(std::move(_value))) : _root.emplace(std::move(_value)));
break;
} else {
const auto& [p] = std::get<Nat::S>(_sv.v());
auto _cell = Nat::S(nullptr);
Nat& _node = _write ? *(*_write = std::make_shared<Nat>(std::move(_cell))) : _root.emplace(std::move(_cell));
_write = &std::get<Nat::S>(_node.v_mut()).a0;
cur = p.get();
continue;
}
}
return std::move(*_root);}
};template <typename A>struct EOU {
  // TYPES
struct Ok {
A a0;
};
struct Err {
Nat a0;
};
using variant_t = std::variant<Ok, Err>;
private:
  // DATA
variant_t v_;
public:
  // CREATORS
EOU() {}
explicit EOU(Ok _v) : v_(std::move(_v)) {}
explicit EOU(Err _v) : v_(std::move(_v)) {}
template <typename CraneU>
EOU(const EOU<CraneU>& _other) : v_([&]() -> variant_t {
if (std::holds_alternative<typename EOU<CraneU>::Ok>(_other.v())) {
const auto& [a0] = std::get<typename EOU<CraneU>::Ok>(_other.v());
return Ok{[&]() -> A {
if constexpr (crane_convertible<A, const CraneU&>) {
return crane_convert<A>(a0);
} else {
throw std::logic_error("unreachable: inactive constructor field at this instantiation");
}
}()};
} else {
const auto& [a0] = std::get<typename EOU<CraneU>::Err>(_other.v());
return Err{a0};
}
}()) {}
static EOU<A> ok(A a0) {
return EOU<A>(Ok{std::move(a0)});}
static EOU<A> err(Nat a0) {
return EOU<A>(Err{std::move(a0)});}
  // MANIPULATORS
inline variant_t& v_mut() {
return v_;}
  // ACCESSORS
const variant_t& v() const {
return v_;}
};struct EOU_monad {
template <typename CraneA0> using m = EOU<CraneA0>;
template <typename CraneA0>
static EOU<CraneA0> ret(CraneA0 a) {
return EOU<CraneA0>::ok(std::move(a));}
template <typename CraneA0, typename CraneA1>
static EOU<CraneA1> bind(EOU<CraneA0> m, crane::fn<EOU<CraneA1>(CraneA0)> k) {
if (std::holds_alternative<typename EOU<CraneA0>::Ok>(m.v_mut())) {
auto& [a] = std::get<typename EOU<CraneA0>::Ok>(m.v_mut());
return k(std::move(a));
} else {
auto& [c] = std::get<typename EOU<CraneA0>::Err>(m.v_mut());
return EOU<CraneA1>::err(std::move(c));
}}
};
static_assert(Monad<EOU_monad>);struct ProvenanceV {
using prov = bool;
constexpr static bool nil_prov() {
return false;}
};
static_assert(Provenance<ProvenanceV>);template <IPtr IPtrI>struct PointerV {
using iptr = typename IPtrI::iptr;
using ptr = std::pair<typename IPtrI::iptr, bool>;
static std::pair<typename IPtrI::iptr, bool> null() {
return std::make_pair(IPtrI::zero_iptr(), ProvenanceV::nil_prov());}
};template <IPtr IPtrI>struct PIV {
using iptr = typename IPtrI::iptr;
static Nat ptr_to_int(typename PointerV<IPtrI>::ptr p) {
return IPtrI::to_Z(std::move(p.first));}
static EOU<typename PointerV<IPtrI>::ptr> int_to_ptr(Nat i, typename ProvenanceV::prov pr) {
return EOU_monad::template bind<typename IPtrI::iptr, std::pair<typename IPtrI::iptr, bool>>(IPtrI::from_Z(std::move(i)), [=, pr = std::move(pr)](const typename IPtrI::iptr& a) {
return EOU_monad::template ret<std::pair<typename IPtrI::iptr, bool>>(std::make_pair(a, pr));
});}
};template <typename iptr>struct Dval {
  // TYPES
struct DPtr {
std::pair<iptr, bool> p;
};
struct DNat {
Nat n;
};
using variant_t = std::variant<DPtr, DNat>;
private:
  // DATA
variant_t v_;
public:
  // CREATORS
Dval() {}
explicit Dval(DPtr _v) : v_(std::move(_v)) {}
explicit Dval(DNat _v) : v_(std::move(_v)) {}
template <typename CraneU>
Dval(const Dval<CraneU>& _other) : v_([&]() -> variant_t {
if (std::holds_alternative<typename Dval<CraneU>::DPtr>(_other.v())) {
const auto& [p] = std::get<typename Dval<CraneU>::DPtr>(_other.v());
return DPtr{std::pair<iptr, bool>(p)};
} else {
const auto& [n] = std::get<typename Dval<CraneU>::DNat>(_other.v());
return DNat{n};
}
}()) {}
static Dval<iptr> dptr(std::pair<iptr, bool> p) {
return Dval<iptr>(DPtr{std::move(p)});}
static Dval<iptr> dnat(Nat n) {
return Dval<iptr>(DNat{std::move(n)});}
  // MANIPULATORS
inline variant_t& v_mut() {
return v_;}
  // ACCESSORS
const variant_t& v() const {
return v_;}
};template <typename iptr> using dbox = std::pair<Dval<iptr>, Nat>;template <typename iptr>struct frame {
std::pair<iptr, bool> fptr;
dbox<iptr> vars;
};struct natIPtr {
using iptr = Nat;
static Nat zero_iptr() {
return Nat::o();}
static EOU<Nat> from_Z(Nat n) {
return EOU_monad::template ret<Nat>(std::move(n));}
static Nat to_Z(Nat n) {
return n;}
};
static_assert(IPtr<natIPtr>);struct RecordFieldOfSectionAlias {
static inline const std::pair<Nat, bool> the_null = crane_any_cast<std::pair<Nat, bool>>(PointerV<natIPtr>::null());static inline const dbox<natIPtr::iptr> packed = std::make_pair(Dval<natIPtr::iptr>::dptr(the_null), Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))));static inline const frame<natIPtr::iptr> fr = frame<natIPtr::iptr>{the_null, packed};
static inline const Nat run = PIV<natIPtr>::ptr_to_int(fr.fptr).add([]() {
auto&& _sv = fr.vars.first;
if (std::holds_alternative<Dval<natIPtr::iptr>::DPtr>(_sv.v())) {
const auto& [p] = std::get<Dval<natIPtr::iptr>::DPtr>(_sv.v());
return PIV<natIPtr>::ptr_to_int(p);
} else {
const auto& [n] = std::get<Dval<natIPtr::iptr>::DNat>(_sv.v());
return n;
}
}());
};
