#pragma once
/// @file
/// Crane bug: a function taking a type family `P : nat -> Type` does not
/// compile when it is called at a constant family such as `fun _ => bool`. The
/// arguments of type `P n` are boxed as `crane::obj` at the call, so the
/// callee's template parameter deduces to `crane::obj`, and its result is
/// returned unconverted from a function declared to return `bool`; the
/// callback, a lambda over `bool`, is not invocable on `crane::obj` either. The
/// standard library's `Nat.max_dec` and `Nat.min_dec` are written through
/// `Nat.max_case` this way, so a plain `if Nat.max_dec a b` fails.

#include <algorithm>
#include <cstdint>
#include <type_traits>
#include <utility>

enum class Comparison { EQ, LT, GT };
/// For having clean interfaces after extraction, CompareSpec is declared in
/// Prop. For some situations, it is nonetheless useful to have a version in
/// Type. Interestingly, these two versions are equivalent.
enum class CompareSpecT { COMPEQT, COMPLTT, COMPGTT };
template <typename A = void> using CompSpecT = CompareSpecT;

struct Datatypes {
  static CompareSpecT CompareSpec2Type(Comparison c);
  template <typename A>
  static CompSpecT<A> CompSpec2Type(const A &_x, const A &_x0, Comparison x);
};

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {
  struct Private_Dec {
    template <typename P, typename F2>
      requires std::is_invocable_r_v<P, F2 &, uint64_t &, uint64_t, const P &>
    static P max_case_strong(uint64_t n, uint64_t m, F2 &&compat, const P &hl,
                             const P &hr) {
      CompareSpecT c = Datatypes::CompSpec2Type<uint64_t>(
          n, m,
          n < m ? Comparison::LT : (m < n ? Comparison::GT : Comparison::EQ));
      switch (c) {
      case CompareSpecT::COMPGTT: {
        return compat(n, std::max(n, m), hl);
      }
      default: {
        return compat(m, std::max(n, m), hr);
      }
      }
    }

    template <typename P, typename F2>
    static P max_case(uint64_t n, uint64_t m, F2 &&x, const P &x0,
                      const P &x1) {
      return max_case_strong<P>(
          n,
          m,
          x,
          [=, x0 = x0]() { return x0; }(),
          [=, x1 = x1]() { return x1; }());
    }

    static bool max_dec(uint64_t n, uint64_t m);
  };

  static bool max_dec(uint64_t n, uint64_t m);
};

struct TypeFamilyConstantMotive {
  template <typename P, typename F2>
  static P pick(uint64_t n, uint64_t m, F2 &&compat, const P &hl, const P &hr) {
    return m <= n ? compat(n, std::max(n, m), hl)
                  : compat(m, std::max(n, m), hr);
  }

  static bool larger_is_first(uint64_t n, uint64_t m);
  static inline const bool first = larger_is_first(5, 3);
  /// The same shape in the standard library.
  static inline const bool max_is_left = (Nat::max_dec(5, 3) ? true : false);
};

template <typename A>
CompSpecT<A> Datatypes::CompSpec2Type(const A &, const A &, Comparison x) {
  return CompareSpec2Type(x);
}
