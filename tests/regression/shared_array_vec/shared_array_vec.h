#pragma once
/// @file
/// A sequence mapped to `crane::shared_array`, as ParseALot maps its DFA
/// tables: built from a list, nested, indexed, matched on, extended at the
/// front, and copied into a list, whose copies share the arrays.

#include <conslist.h>
#include <cstdint>
#include <shared_array.h>
#include <utility>

struct List {
  template <typename A, typename B, typename F0>
  static A fold_left(F0 &&f, const crane::list<B> &l, A a0);
};

struct ListDef {
  template <typename A, typename B, typename F0>
  static crane::list<B> map(F0 &&f, const crane::list<A> &l);
};

struct SharedArrayVec {
  template <typename X, typename P, typename F1>
  static P vec_rect(P f, F1 &&f0, const crane::shared_array<X> &v) {
    if (v.empty()) {
      return f;
    }
    const X &y = v.front();
    crane::shared_array<X> v0 = v.drop(1);
    return f0(y, v0, vec_rect<X, P>(std::move(f), f0, v0));
  }

  template <typename X, typename P, typename F1>
  static P vec_rec(P f, F1 &&f0, const crane::shared_array<X> &v) {
    return vec_rect<X, P>(std::move(f), f0, v);
  }

  template <typename X>
  static X vec_nth(const crane::shared_array<X> &v, uint64_t n, X d) {
    if (v.empty()) {
      return d;
    }
    const X &h = v.front();
    crane::shared_array<X> t = v.drop(1);
    if (n == 0) {
      return h;
    }
    uint64_t m = n - 1;
    return vec_nth<X>(t, m, std::move(d));
  }

  static uint64_t vec_sum(const crane::shared_array<uint64_t> &v);
  static inline const crane::shared_array<crane::shared_array<uint64_t>> table =
      crane::shared_array<crane::shared_array<uint64_t>>::of_range(
          ListDef::map<crane::list<uint64_t>, crane::shared_array<uint64_t>>(
              [](crane::list<uint64_t> _x0) -> crane::shared_array<uint64_t> {
                return crane::shared_array<uint64_t>::of_range(_x0);
              },
              crane::cons(
                  crane::cons(
                      UINT64_C(1),
                      crane::cons(
                          UINT64_C(2),
                          crane::cons(UINT64_C(3), crane::list<uint64_t>{}))),
                  crane::cons(
                      crane::cons(
                          UINT64_C(4),
                          crane::cons(UINT64_C(5), crane::list<uint64_t>{})),
                      crane::cons(
                          crane::list<uint64_t>{},
                          crane::cons(
                              crane::cons(UINT64_C(6), crane::list<uint64_t>{}),
                              crane::list<crane::list<uint64_t>>{}))))));
  static inline const crane::list<
      crane::shared_array<crane::shared_array<uint64_t>>> copies =
      crane::cons(
          table,
          crane::cons(
              table,
              crane::cons(
                  table.push_front(crane::shared_array<uint64_t>::of_range(
                      crane::cons(UINT64_C(7), crane::list<uint64_t>{}))),
                  crane::list<
                      crane::shared_array<crane::shared_array<uint64_t>>>{})));
  static inline const uint64_t result =
      vec_nth<uint64_t>(
          vec_nth<crane::shared_array<uint64_t>>(
              table, 1, crane::shared_array<uint64_t>{}),
          1, UINT64_C(0)) +
      vec_nth<uint64_t>(
          vec_nth<crane::shared_array<uint64_t>>(
              table, 2, crane::shared_array<uint64_t>{}),
          0, UINT64_C(100)) +
      vec_sum(vec_nth<crane::shared_array<uint64_t>>(
          table, 0, crane::shared_array<uint64_t>{})) +
      List::fold_left<uint64_t,
                      crane::shared_array<crane::shared_array<uint64_t>>>(
          [](uint64_t acc,
             const crane::shared_array<crane::shared_array<uint64_t>> &t) {
            return acc + vec_sum(vec_nth<crane::shared_array<uint64_t>>(
                             t, 0, crane::shared_array<uint64_t>{}));
          },
          copies,
          UINT64_C(0));
};

template <typename A, typename B, typename F0>
A List::fold_left(F0 &&f, const crane::list<B> &l, A a0) {
  if (l.empty()) {
    return a0;
  }
  const B &b = l.front();
  crane::list<B> l0 = l.tail();
  return fold_left<A, B>(f, l0, f(std::move(a0), b));
}

template <typename A, typename B, typename F0>
crane::list<B> ListDef::map(F0 &&f, const crane::list<A> &l) {
  if (l.empty()) {
    return crane::list<B>{};
  }
  const A &a = l.front();
  crane::list<A> l0 = l.tail();
  return crane::cons(f(a), map<A, B>(f, l0));
}
