#pragma once
/// @file

#include <cstdint>
#include <type_traits>
#include <variant>

struct NameClashBindingReuse {
  /// Test: structured binding names (d_a0 etc.) reused across matches.
  /// Particularly tricky when matches are NOT wrapped in IIFEs (i.e.
  /// statement-position matches vs expression-position matches).
  struct pair_nat {
    // DATA
    uint64_t a0;
    uint64_t a1;

    // ACCESSORS
    pair_nat clone() const { return {a0, a1}; }

    // CREATORS
    static pair_nat mkpairnat(uint64_t a0, uint64_t a1) { return {a0, a1}; }

    /// Single-constructor match inside single-constructor match. Neither needs
    /// an if guard, just structured bindings. Could be tricky if both are in
    /// the same block without scoping.
    pair_nat flat_combine(const pair_nat &p2) const {
      const auto &[a1, b1] = *this;
      const auto &[a2, b2] = p2;
      return pair_nat::mkpairnat(a1 + a2, b1 + b2);
    }

    /// Same but as let-bindings (each match is an expression → IIFE).
    uint64_t add_pairs_let(const pair_nat &p2) const {
      uint64_t sum1 = [&]() {
        const auto &[a, b] = *this;
        return a + b;
      }();
      uint64_t sum2 = [&]() {
        const auto &[a, b] = p2;
        return a + b;
      }();
      return sum1 + sum2;
    }

    /// Two matches in sequence, both on pair_nat. Both generate d_a0, d_a1
    /// structured bindings.
    uint64_t add_pairs(const pair_nat &p2) const {
      const auto &[a1, b1] = *this;
      const auto &[a2, b2] = p2;
      return a1 + b1 + a2 + b2;
    }

    template <typename P, typename F> P pair_nat_rec(F &&mkPairNat) const {
      return this->template pair_nat_rect<P>(mkPairNat);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &, const uint64_t &>
    P pair_nat_rect(F &&mkPairNat) const {
      const auto &[n, n0] = *this;
      return mkPairNat(n, n0);
    }
  };

  struct triple_nat {
    // DATA
    uint64_t a0;
    uint64_t a1;
    uint64_t a2;

    // ACCESSORS
    triple_nat clone() const { return {a0, a1, a2}; }

    // CREATORS
    static triple_nat mktriplenat(uint64_t a0, uint64_t a1, uint64_t a2) {
      return {a0, a1, a2};
    }

    uint64_t cascade_and_match() const {
      const auto &_sv = this->cascade();
      const auto &[a, b] = _sv;
      return a + b;
    }

    /// Match where the binding variable is used as scrutinee of another match.
    pair_nat cascade() const {
      const auto &[x, y, z] = *this;
      return pair_nat::mkpairnat(x + y, z);
    }

    /// Nested match: outer match on triple, inner match on pair. Both have
    /// d_a0, d_a1; inner should get d_a00, d_a10.
    uint64_t combine(const pair_nat &p) const {
      const auto &[x, y, z] = *this;
      const auto &[a, b] = p;
      return x + y + z + a + b;
    }

    template <typename P, typename F> P triple_nat_rec(F &&mkTripleNat) const {
      return this->template triple_nat_rect<P>(mkTripleNat);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &, const uint64_t &,
                                     const uint64_t &>
    P triple_nat_rect(F &&mkTripleNat) const {
      const auto &[n, n0, n1] = *this;
      return mkTripleNat(n, n0, n1);
    }
  };
};
