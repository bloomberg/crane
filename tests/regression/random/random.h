#pragma once
/// @file
/// Randomness effects (`Monads.Random`): each operation.

#include <algorithm>
#include <crane_itree.h>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <persistent_array.h>
#include <random>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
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

struct RandomDefs {
  /// A generator with a seed from the system: other numbers each time.
  static std::shared_ptr<std::mt19937_64> system_generator();
  /// The greatest `int` that may be reduced modulo @p n: up to it there are
  /// equally many for each remainder. @p n is not 0.
  static int64_t last_fair(int64_t n);
  /// What is made of the number @p x drawn for one below @p n: its remainder,
  /// or another try.
  static Sum<std::monostate, int64_t> reduce(int64_t n, int64_t x);
  /// A number from 0 to `n - 1`, each as likely; 0 if @p n is 0.
  static int64_t random_below(const std::shared_ptr<std::mt19937_64> &g,
                              int64_t n);
  /// The same, from the system.
  static int64_t system_below(int64_t n);
  /// A number from @p low to @p high, both included, each as likely; @p low if
  /// @p high is less.
  static int64_t random_between(const std::shared_ptr<std::mt19937_64> &g,
                                int64_t low, int64_t high);
  /// `true` or `false`, as likely.
  static bool random_bool(const std::shared_ptr<std::mt19937_64> &g);
  /// `true` in @p times of @p out_of cases: always if @p times is @p out_of or
  /// more.
  static bool random_chance(const std::shared_ptr<std::mt19937_64> &g,
                            int64_t times, int64_t out_of);
  /// A number from 0 to 1, 1 not included: a multiple of 2^-53, each as likely.
  static double random_float(const std::shared_ptr<std::mt19937_64> &g);
  /// One of the elements of @p a, each as likely; `None` if there are none.
  template <typename A>
  static std::optional<A> choose(const std::shared_ptr<std::mt19937_64> &g,
                                 const persistent_array<A> &a);
  /// @p a with the elements at @p i and @p j exchanged.
  template <typename A>
  static persistent_array<A> exchange(persistent_array<A> a, int64_t i,
                                      int64_t j);
  /// One step of `shuffle`, with the elements from `n` on in place: one of the
  /// `n` before goes last among them.
  template <typename A>
  static Sum<std::pair<int64_t, persistent_array<A>>, persistent_array<A>>
  shuffle_step(const std::shared_ptr<std::mt19937_64> &g,
               std::pair<int64_t, persistent_array<A>> sofar);
  /// The elements of @p a in another order, each order as likely as @p g's
  /// numbers can make it.
  template <typename A>
  static persistent_array<A> shuffle(const std::shared_ptr<std::mt19937_64> &g,
                                     const persistent_array<A> &a);
};

struct RandomTest {
  static std::shared_ptr<std::mt19937_64> seeded(int64_t seed);
  static std::shared_ptr<std::mt19937_64> unseeded();
  static int64_t any(const std::shared_ptr<std::mt19937_64> &g);
  static int64_t below(const std::shared_ptr<std::mt19937_64> &g, int64_t n);
  static int64_t between(const std::shared_ptr<std::mt19937_64> &g, int64_t low,
                         int64_t high);
  static bool coin(const std::shared_ptr<std::mt19937_64> &g);
  static bool chance(const std::shared_ptr<std::mt19937_64> &g, int64_t times,
                     int64_t out_of);
  static double fraction(const std::shared_ptr<std::mt19937_64> &g);
  static std::optional<int64_t>
  one_of(const std::shared_ptr<std::mt19937_64> &g,
         const persistent_array<int64_t> &a);
  static persistent_array<int64_t>
  shuffled(const std::shared_ptr<std::mt19937_64> &g,
           const persistent_array<int64_t> &a);
  static int64_t secret();
  static int64_t secret_below(int64_t n);
  static std::string token(int64_t n);
  /// Two dice: the example of `RandomDefs.v`.
  static int64_t roll(const std::shared_ptr<std::mt19937_64> &g);
};

template <typename A>
std::optional<A> RandomDefs::choose(const std::shared_ptr<std::mt19937_64> &g,
                                    const persistent_array<A> &a) {
  if (a.length() == INT64_C(0)) {
    return std::optional<A>();
  }
  int64_t i = random_below(g, a.length());
  return std::make_optional<A>(a.get(i));
}

template <typename A>
persistent_array<A> RandomDefs::exchange(persistent_array<A> a, int64_t i,
                                         int64_t j) {
  A x = a.get(i);
  A y = a.get(j);
  return (std::move(a).set(i, y)).set(j, x);
}

template <typename A>
Sum<std::pair<int64_t, persistent_array<A>>, persistent_array<A>>
RandomDefs::shuffle_step(const std::shared_ptr<std::mt19937_64> &g,
                         std::pair<int64_t, persistent_array<A>> sofar) {
  auto [n, a] = std::move(sofar);
  if (n <= INT64_C(1)) {
    return Sum<std::pair<int64_t, persistent_array<A>>,
               persistent_array<A>>::inr(std::move(a));
  }
  int64_t i = random_below(g, n);
  int64_t n0 = static_cast<int64_t>((static_cast<uint64_t>(n) - 1) &
                                    UINT64_C(9223372036854775807));
  return Sum<std::pair<int64_t, persistent_array<A>>, persistent_array<A>>::inl(
      std::make_pair(n0, exchange<A>(std::move(a), i, n0)));
}

template <typename A>
persistent_array<A>
RandomDefs::shuffle(const std::shared_ptr<std::mt19937_64> &g,
                    const persistent_array<A> &a) {
  auto f = [=](std::pair<int64_t,
                         persistent_array<A>> _x0)
      -> Sum<std::pair<int64_t, persistent_array<A>>, persistent_array<A>> {
    return shuffle_step<A>(g, std::move(_x0));
  };
  return itree_iter(std::move(f), std::make_pair(a.length(), a));
}
