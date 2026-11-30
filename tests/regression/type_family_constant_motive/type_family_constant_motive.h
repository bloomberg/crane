#pragma once
/// @file
/// Crane bug: a function taking a type family `P : nat -> Type` does not
/// compile when it is called at a constant family such as `fun _ => bool`.
/// The arguments of type `P n` are boxed as `crane::obj` at the call, so the
/// callee's template parameter deduces to `crane::obj`, and its result is
/// returned unconverted from a function declared to return `bool`; the
/// callback, a lambda over `bool`, is not invocable on `crane::obj` either.
/// The standard library's <tt>Nat\.max_dec</tt> and <tt>Nat\.min_dec</tt> are
/// written
/// through <tt>Nat\.max_case</tt> this way, so a plain <tt>if Nat\.max_dec a
/// b</tt> fails.

#include <algorithm>
#include <cstdint>
#include <type_traits>
#include <utility>

enum class Comparison;
enum class CompareSpecT;
enum class Comparison { EQ, LT, GT };
/// For having clean interfaces after extraction, CompareSpec is declared
/// in Prop. For some situations, it is nonetheless useful to have a
/// version in Type. Interestingly, these two versions are equivalent.
enum class CompareSpecT { COMPEQT, COMPLTT, COMPGTT };
template <typename a = void> using CompSpecT = CompareSpecT;

struct Datatypes {
  static CompareSpecT CompareSpec2Type(Comparison c);
  template <typename T1>
  static CompSpecT<T1> CompSpec2Type(const T1 &_x, const T1 &_x0,
                                     Comparison x0_);
};

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {
  struct Private_Dec {
    template <typename T1, typename F2>
      requires std::is_invocable_r_v<T1, F2 &, uint64_t &, uint64_t, const T1 &>
    static T1 max_case_strong(uint64_t n, uint64_t m, F2 &&compat, const T1 &hl,
                              const T1 &hr) {
      CompareSpecT c = Datatypes::template CompSpec2Type<uint64_t>(
          n, m,
          (n < m ? Comparison::LT : (m < n ? Comparison::GT : Comparison::EQ)));
      switch (c) {
      case CompareSpecT::COMPGTT: {
        return compat(n, std::max(n, m), hl);
      }
      default: {
        return compat(m, std::max(n, m), hr);
      }
      }
    }

    template <typename T1, typename F2>
    static T1 max_case(uint64_t n, uint64_t m, F2 &&x, const T1 &x0,
                       const T1 &x1) {
      return max_case_strong<T1>(
          n,
          m,
          x,
          [=, x0 = x0]() { return x0; }(),
          [=, x1 = x1]() { return x1; }());
    }

    static bool max_dec(uint64_t n, uint64_t m);
  };

  static bool max_dec(uint64_t x0_, uint64_t x1_);
};

struct TypeFamilyConstantMotive {
  template <typename T1, typename F2>
  static T1 pick(uint64_t n, uint64_t m, F2 &&compat, const T1 &hl,
                 const T1 &hr) {
    if (m <= n) {
      return compat(n, std::max(n, m), hl);
    }
    return compat(m, std::max(n, m), hr);
  }

  static bool larger_is_first(uint64_t n, uint64_t m);
  static inline const bool first = larger_is_first(UINT64_C(5), UINT64_C(3));
  /// The same shape in the standard library.
  static inline const bool max_is_left =
      (Nat::max_dec(UINT64_C(5), UINT64_C(3)) ? true : false);
};

template <typename T1>
CompSpecT<T1> Datatypes::CompSpec2Type(const T1 &, const T1 &, Comparison x0_) {
  return Datatypes::CompareSpec2Type(x0_);
}
