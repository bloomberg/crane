#pragma once
/// @file
/// A record of the operations of a monad is made for `itree ioE`, with
/// `ITree.bind` under the binders of the field. The record's carrier is a
/// suspended action. Next to `monad_class_itree_action_performed_early`, an
/// instance of a class. Found by cranefuzz round 59 (hand probe). Expected: `t`
/// prints "t" and answers 2.

#include "crane_fn.h"
#include <cstdint>
#include <iostream>
#include <utility>
#include <variant>

struct ItreeMonadRecordBind {
  template <typename M> struct monad {
    crane::fn<M(crane::obj)> mret;
    crane::fn<M(M, crane::fn<M(crane::obj)>)> mbind;

    // ACCESSORS
    template <typename U> operator monad<U>() const {
      return {crane_convert<crane::fn<U(crane::obj)>>(mret),
              crane_convert<crane::fn<U(U, crane::fn<U(crane::obj)>)>>(mbind)};
    }
  };

  template <template <typename> class M, typename A>
  static M<A> mret(const monad<M<crane::obj>> &m, const A &x) {
    return crane_container_cast<M<A>>(m.mret(x));
  }

  template <template <typename> class M, typename A, typename B, typename F>
  static M<B> mbind(const monad<M<crane::obj>> &m, M<A> x, F &&x0) {
    return crane_container_cast<M<B>>(
        m.mbind(crane_container_cast<M<crane::obj>>(std::move(x)),
                crane_erase_fn<M<crane::obj>>(x0)));
  }

  [[gnu::used]] static inline const monad<crane::fn<crane::obj()>> io = []() {
    return monad<crane::fn<crane::obj()>>{
        crane_erase_fn<crane::fn<crane::obj()>>([](const auto &x) {
          return [=]() { return crane::obj(x); };
        }),
        [](const auto &m, const auto &k) {
          return [=]() {
            crane::obj eta_ = m();
            return k(eta_)();
          };
        }};
  }();
  static uint64_t t();
};
