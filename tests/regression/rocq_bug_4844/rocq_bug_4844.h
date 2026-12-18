#pragma once
/// @file

#include "crane_fn.h"
#include <stdexcept>
#include <type_traits>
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

  template <typename U0, typename U1>
    requires crane_convertible<A, const U0 &> &&
             crane_convertible<B, const U1 &>
  Sum(const Sum<U0, U1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Sum<U0, U1>::Inl>(_other.v())) {
            const auto &[a0] = std::get<typename Sum<U0, U1>::Inl>(_other.v());
            return Inl{[&]() -> A {
              if constexpr (crane_convertible<A, const U0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] = std::get<typename Sum<U0, U1>::Inr>(_other.v());
            return Inr{[&]() -> B {
              if constexpr (crane_convertible<B, const U1 &>) {
                return crane_convert<B>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct RocqBug4844 {
  static inline const Sum<crane::obj, crane::obj> semilogic =
      Sum<crane::obj, crane::obj>::inl(crane::obj());
  enum class SomeType { BUILD_SOMETYPE };
  using ST = crane::obj;
  static constexpr SomeType SomeTrue = SomeType::BUILD_SOMETYPE;
  using abstrSum = Sum<ST, ST>;
  static inline const abstrSum semilogic_ =
      crane::any_cast<abstrSum>(semilogic);

  struct box {
    // DATA
    Sum<ST, ST> a0;

    // ACCESSORS
    box clone() const { return {a0}; }

    // CREATORS
    static box box0(Sum<ST, ST> a0) { return {std::move(a0)}; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const Sum<ST, ST> &>
  static P box_rect(F &&box0, const box &b) {
    const auto &[s] = b;
    return box0(s);
  }

  template <typename P, typename F> static P box_rec(F &&box0, const box &b) {
    return box_rect<P>(box0, b);
  }

  static inline const box boxed_semilogic = box::box0(semilogic);
};
