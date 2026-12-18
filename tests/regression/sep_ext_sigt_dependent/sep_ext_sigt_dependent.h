#pragma once
/// @file

#include "crane_fn.h"
#include <cstdint>
#include <stdexcept>
#include <utility>
#include <variant>

using tag_type = crane::obj;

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

  A projT1() const {
    const auto &[a, _] = *this;
    return a;
  }
};

enum class Tag { TAGA, TAGB, TAGC };

struct Packer {
  static inline const SigT<Tag, tag_type> pack_a =
      SigT<Tag, tag_type>::existt(Tag::TAGA, std::monostate{});
  static SigT<Tag, tag_type> pack_b(uint64_t n);
  static SigT<Tag, tag_type> pack_c(bool b);
  static Tag get_tag(const SigT<Tag, tag_type> &x);
};
