#pragma once
/// @file

#include "crane_fn.h"
#include <cstdint>
#include <deque>
#include <stdexcept>
#include <utility>
#include <variant>

using input_ty = crane::obj;
using output_ty = crane::obj;

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename U0, typename U1>
    requires crane_convertible<U0, const A &> &&
             crane_convertible<U1, const P &>
  operator SigT<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const P &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }
};

enum class Tag { TAGA, TAGB };
using action_entry = SigT<Tag, crane::fn<output_ty(input_ty)>>;
const action_entry my_action =
    SigT<Tag, crane::fn<crane::obj(crane::obj)>>::existt(
        Tag::TAGA, crane_erase_fn([](const crane::obj &tup) -> crane::obj {
          const auto &[x, y0] =
              crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
          const auto &[xs, y] =
              crane::any_cast<std::pair<crane::obj, crane::obj>>(y0);
          return [](auto _a0, auto _a1) {
            _a1.push_front(_a0);
            return _a1;
          }(std::make_pair(crane::obj(crane::any_cast<uint64_t>(x)),
                           crane::obj(crane::any_cast<uint64_t>(y))),
            crane::any_cast<std::deque<crane::obj>>(xs));
        }));
SigT<Tag, output_ty>
apply_entry(const SigT<Tag, crane::fn<crane::obj(crane::obj)>> &e);
uint64_t get_length(const SigT<Tag, output_ty> &r);
const uint64_t test_result = get_length(apply_entry(my_action));
