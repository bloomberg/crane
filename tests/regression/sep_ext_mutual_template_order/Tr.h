#pragma once
/// @file

#include <type_traits>
#include <variant>

#include "Ty.h"

namespace Tr {
/// A mutual group of free functions: the types live in another file, so they
/// are not methods. Each calls the other with explicit template arguments,
/// which C++ looks up where the call is written -- so the header declares the
/// group before defining it.
template <typename A, typename B, typename F>
  requires std::is_invocable_r_v<B, F &, const A &>
Ty::Tree<B> tmap(F &&f, const Ty::Tree<A> &t);
template <typename A, typename B, typename F>
Ty::Forest<B> fmap(F &&f, const Ty::Forest<A> &fs);

template <typename A, typename B, typename F>
  requires std::is_invocable_r_v<B, F &, const A &>
Ty::Tree<B> tmap(F &&f, const Ty::Tree<A> &t) {
  const auto &[a, fs] = std::get<typename Ty::Tree<A>::Node>(t.v());
  return Ty::Tree<B>::node(f(a), fmap<A, B>(f, *fs));
}

template <typename A, typename B, typename F>
Ty::Forest<B> fmap(F &&f, const Ty::Forest<A> &fs) {
  if (std::holds_alternative<typename Ty::Forest<A>::Nil>(fs.v())) {
    return Ty::Forest<B>::nil();
  }
  const auto &[t, r] = std::get<typename Ty::Forest<A>::Cons>(fs.v());
  return Ty::Forest<B>::cons(tmap<A, B>(f, *t), fmap<A, B>(f, *r));
}
} // namespace Tr
