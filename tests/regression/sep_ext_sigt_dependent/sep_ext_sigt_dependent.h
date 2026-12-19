#pragma once
/// @file

#include "obj.h"
#include <cstdint>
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
