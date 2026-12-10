#pragma once
/// @file

#include "saturating.h"
#include <algorithm>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <utility>
#include <variant>

#include "Datatypes.h"
#include "Decimal.h"
#include "Hexadecimal.h"
#include "Number.h"

namespace Nat {
struct NumberNotations {};

/// This file is meant to be used as a whole module, without importing it,
/// leading to qualified definitions (e.g. Nat.pred).
using t = uint64_t;
inline constexpr uint64_t zero = 0;
inline constexpr uint64_t one = 1;
inline constexpr uint64_t two = 2;
uint64_t succ(uint64_t x);
bool even(uint64_t n);
bool odd(uint64_t n);
uint64_t pow(uint64_t n, uint64_t m);
uint64_t tail_add(uint64_t n, uint64_t m);
/// `tail_addmul r n m` is `r + n * m`.
uint64_t tail_addmul(uint64_t r, uint64_t n, uint64_t m);
uint64_t tail_mul(uint64_t n, uint64_t m);
uint64_t of_uint_acc(const Decimal::Uint &d, uint64_t acc);
uint64_t of_uint(const Decimal::Uint &d);
uint64_t of_hex_uint_acc(const Hexadecimal::Uint &d, uint64_t acc);
uint64_t of_hex_uint(const Hexadecimal::Uint &d);
uint64_t of_num_uint(const Number::Uint &d);
Decimal::Uint to_little_uint(uint64_t n, Decimal::Uint acc);
Decimal::Uint to_uint(uint64_t n);
Hexadecimal::Uint to_little_hex_uint(uint64_t n, Hexadecimal::Uint acc);
Hexadecimal::Uint to_hex_uint(uint64_t n);
Number::Uint to_num_uint(uint64_t n);
Number::Uint to_num_hex_uint(uint64_t n);
std::optional<uint64_t> of_int(const Decimal::Signed_int &d);
std::optional<uint64_t> of_hex_int(const Hexadecimal::Signed_int &d);
std::optional<uint64_t> of_num_int(const Number::Signed_int &d);
Decimal::Signed_int to_int(uint64_t n);
Hexadecimal::Signed_int to_hex_int(uint64_t n);
Number::Signed_int to_num_int(uint64_t n);
/// This division is linear and tail-recursive. In `divmod`, @p y is the
/// predecessor of the actual divisor, and @p u is @p y minus the real
/// remainder.
std::pair<uint64_t, uint64_t> divmod(uint64_t x, uint64_t y, uint64_t q,
                                     uint64_t u);
/// We use Euclid algorithm, which is normally not structural, but Rocq is now
/// clever enough to accept this (behind modulo there is a subtraction, which
/// now preserves being a subterm).
uint64_t gcd(uint64_t a, uint64_t b);
uint64_t square(uint64_t n);
/// The following square root function is linear (and tail-recursive). With
/// Peano representation, we can't do better. For faster algorithm, see
/// Psqrt/Zsqrt/Nsqrt...
///
/// We search the square root of n = k + p^2 + (q - r) with q = 2p and
/// 0\<=r\<=q. We start with p=q=r=0, hence looking for the square root of n =
/// k. Then we progressively decrease k and r. When k = S k' and r=0, it means
/// we can use (S p) as new sqrt candidate, since (S k')+p^2+2p = k'+(S p)^2.
/// When k reaches 0, we have found the biggest p^2 square contained in n, hence
/// the square root of n is p.
uint64_t sqrt_iter(uint64_t k, uint64_t p, uint64_t q, uint64_t r);
uint64_t sqrt(uint64_t n);
/// This base-2 logarithm is linear and tail-recursive.
///
/// In `log2_iter`, we maintain the logarithm @p p of the counter @p q, while
/// @p r is the distance between @p q and the next power of 2, more precisely
/// `q + S r = 2^(S p)` and `r<2^p`. At each recursive call, @p q goes up while
/// @p r goes down. When @p r is 0, we know that @p q has almost reached a power
/// of 2, and we increase @p p at the next call, while resetting @p r to @p q.
///
/// Graphically (numbers are @p q, stars are @p r) :
///
/// @code
///                     10
///                   9
///                 8
///               7   *
///             6       *
///           5           ...
///         4
///       3   *
///     2       *
///   1   *       *
/// 0   *   *       *
/// @endcode
///
/// We stop when @p k, the global downward counter reaches 0. At that moment,
/// @p q is the number we're considering (since `k+q` is invariant), and @p p
/// its logarithm.
uint64_t log2_iter(uint64_t k, uint64_t p, uint64_t q, uint64_t r);
uint64_t log2(uint64_t n);
/// We provide here some bitwise operations for unary numbers. Some might be
/// really naive, they are just there for fulfilling the same interface as other
/// for natural representations. As soon as binary representations such as
/// NArith are available, it is clearly better to convert to/from them and use
/// their ops.
uint64_t div2(uint64_t n);
bool testbit(uint64_t a, uint64_t n);
uint64_t shiftl(uint64_t a, uint64_t n);
uint64_t shiftr(uint64_t a, uint64_t n);

template <typename F>
uint64_t bitwise(F &&op, uint64_t n, uint64_t a, uint64_t b) {
  if (n == 0) {
    return 0;
  }
  uint64_t n_ = n - 1;
  return (op(odd(a), odd(b)) ? UINT64_C(1) : UINT64_C(0)) +
         2 * bitwise(op, n_, div2(a), div2(b));
}

uint64_t land(uint64_t a, uint64_t b);
uint64_t lor(uint64_t a, uint64_t b);
uint64_t ldiff(uint64_t a, uint64_t b);
uint64_t lxor(uint64_t a, uint64_t b);
} // namespace Nat
