#pragma once
/// @file

#include <cstdint>
#include <stdexcept>
#include <utility>

struct UnsoundAxioms {
  template <typename A, typename B> static B unsafe_cast(const A &) {
    throw std::logic_error(
        "unrealized axiom: "
        "CraneTestsRegression.unsound_axioms.UnsoundAxioms.UnsoundAxioms.unsafe_cast");
  }

  template <typename A> static A choose() {
    throw std::logic_error(
        "unrealized axiom: "
        "CraneTestsRegression.unsound_axioms.UnsoundAxioms.UnsoundAxioms.choose");
  }

  struct Rec {
    uint64_t f1;
    uint64_t f2;
  };

  static uint64_t cast_confusion(const Rec &r);
  static uint64_t choose_in_match(const Rec &r);

  struct ProofRec {
    uint64_t pf_val;
    uint64_t pf_val2;
  };

  static uint64_t extract_proof_computation(const ProofRec &pr);
  static bool use_type_eq(uint64_t n);
  static Rec impossible_rec();
  static uint64_t use_impossible();
  static uint64_t from_false(const Rec &_x);
  static uint64_t prop_as_type();
  static uint64_t use_prop_as_type(const Rec &r);
};
