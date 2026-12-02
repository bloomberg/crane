#pragma once
/// @file
/// Found by Ephyra round 23 (in the BDE flavour; std fails the same way). In a
/// function polymorphic in `A`,
/// `let pp := (0, @inr A pt p) in let sb := snd pp in match sb with inl _ => 1 | inr _ => 2 end`.
/// Expected: compiles, `result = 2`. Fixed: "static assertion failed ...: type
/// not found in type list" (BDE: "Variant_HasUniqueType"): the match tested
/// `sb`, a `Sum<T1, pt>`, with
/// `std::holds_alternative<typename Sum<crane::obj, pt>::Inl>`. The value
/// `(0, inr p)` does not mention `A`, and extraction generalised `pp`'s
/// inferred type, so `snd pp` read `A`'s position open. Once a let's value is
/// extracted, what inference left open in its binder type is now filled from
/// the Rocq annotation, where that names only the definition's own type
/// variables. Same cause as `poly_sum_payload_obj`.

#include <cstdint>
#include <utility>
#include <variant>

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct SndPairPolySumScrutinee {
  struct pt {
    uint64_t px;
    bool py;
  };

  template <typename A> static uint64_t f(const A &) {
    std::pair<uint64_t, Sum<A, pt>> pp =
        std::make_pair(UINT64_C(0), Sum<A, pt>::inr(pt{UINT64_C(0), true}));
    Sum<A, pt> sb = std::move(pp.second);
    if (std::holds_alternative<typename Sum<A, pt>::Inl>(sb.v_mut())) {
      return 1;
    } else {
      return 2;
    }
  }

  static inline const uint64_t result = f<bool>(true);
};
