#pragma once
/// @file

#include "obj.h"
#include <stdexcept>
#include <utility>

namespace Logic {
struct EqNotations {};

template <typename P> P True_rect(P f) { return f; }

template <typename P> P True_rec(P f) { return True_rect<P>(std::move(f)); }

template <typename P> P False_rect() { throw std::logic_error("absurd case"); }

template <typename T1>
const T1 False_rec = [](crane::obj) { return False_rect<T1>(); };

template <typename P> P and_rect(const P &f) { return f; }

template <typename P> P and_rec(const P &f) { return and_rect<P>(f); }

template <typename A, typename P> P eq_rect(const A &, P f, const A &) {
  return f;
}

template <typename A, typename P> P eq_rec(const A &_x, P f, const A &_x0) {
  return eq_rect<A, P>(_x, std::move(f), _x0);
}

template <typename A, typename P> P eq_rec_r(const A &_x, P h, const A &_x0) {
  return eq_rect<A, P>(_x, std::move(h), _x0);
}

template <typename A, typename P> P eq_rect_r(const A &_x, P h, const A &_x0) {
  return eq_rect<A, P>(_x, std::move(h), _x0);
}

template <typename P0> P0 ex_rect(const P0 &f) { return and_rect<P0>(f); }

template <typename P0> P0 ex_rec(const P0 &f) { return and_rect<P0>(f); }

template <typename Q> Q eq_ex_rect(const Q &f) { return and_rect<Q>(f); }

template <typename Q> Q eq_ex_rec(const Q &p) { return eq_ex_rect<Q>(p); }

/// In order to have a performant `inversion_sigma`, we define specialized
/// versions for when we have constructors on one or both sides of the equality
template <typename Q> Q eq_ex_rect_ex_intro_l(const Q &p) {
  return eq_ex_rect<Q>(p);
}

template <typename Q> Q eq_ex_rect_ex_intro_r(const Q &p) {
  return eq_ex_rect<Q>(p);
}

template <typename Q> Q eq_ex_rect_ex_intro(const Q &p) {
  return eq_ex_rect<Q>(p);
}

template <typename Q> Q eq_ex_rect_uncurried(Q f) {
  return eq_ex_rect<Q>([=, f = std::move(f)]() { return f; }());
}

template <typename Q> Q eq_ex_rec_uncurried(Q p) {
  return eq_ex_rect_uncurried<Q>(std::move(p));
}

template <typename P0> P0 ex2_rect(const P0 &f) { return f; }

template <typename P0> P0 ex2_rec(const P0 &f) { return ex2_rect<P0>(f); }

template <typename R> R eq_ex2_rect(const R &f) { return ex2_rect<R>(f); }

template <typename R> R eq_ex2_rec(const R &p) { return eq_ex2_rect<R>(p); }

/// In order to have a performant `inversion_sigma`, we define specialized
/// versions for when we have constructors on one or both sides of the equality
template <typename R> R eq_ex2_rect_ex_intro2_l(const R &p) {
  return eq_ex2_rect<R>(p);
}

template <typename R> R eq_ex2_rect_ex_intro2_r(const R &p) {
  return eq_ex2_rect<R>(p);
}

template <typename R> R eq_ex2_rect_ex_intro2(const R &p) {
  return eq_ex2_rect<R>(p);
}

template <typename R> R eq_ex2_rect_uncurried(R f) {
  return eq_ex2_rect<R>([=, f = std::move(f)]() { return f; }());
}

template <typename R> R eq_ex2_rec_uncurried(R p) {
  return eq_ex2_rect_uncurried<R>(std::move(p));
}
} // namespace Logic
