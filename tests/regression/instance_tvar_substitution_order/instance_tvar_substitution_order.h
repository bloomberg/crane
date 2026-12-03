#pragma once
/// @file
/// Crane bug: an instance whose class arguments mention its own type variable
/// in more than one position gets a method signature substituted twice. For
/// `Instance unw {A} : Conv (wrap A) A`, the class's `A` maps to `wrap A'` and
/// its `B` to `A'`, but the substitutions are applied one after the other over
/// a shared variable numbering, so `B` -\> `A'` is then rewritten again by `A`
/// -\> `wrap A'`, and the method is emitted as `wrap<T1> conv(wrap<T1>)`. Its
/// body returns the unwrapped value: "no viable conversion from returned value
/// of type 'const unsigned long long' to function return type 'wrap\<unsigned
/// long long\>'".

#include <concepts>
#include <cstdint>
#include <type_traits>
#include <utility>
#include <variant>

template <typename I, typename A, typename B>
concept Conv = requires {
  { I::conv(std::declval<A>()) } -> std::convertible_to<B>;
};

struct InstanceTvarSubstitutionOrder {
  template <typename A> struct wrap {
    // DATA
    A a0;

    // ACCESSORS
    wrap<A> clone() const { return {a0}; }

    // CREATORS
    static wrap<A> w(A a0) { return {std::move(a0)}; }
  };

  template <typename A, typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const A &>
  static P wrap_rect(F &&w, const wrap<A> &w0) {
    const auto &[a] = w0;
    return w(a);
  }

  template <typename A, typename P, typename F>
  static P wrap_rec(F &&w, const wrap<A> &w0) {
    return wrap_rect<A, P>(w, w0);
  }

  template <typename T1> struct unw {
    static T1 conv(wrap<T1> w) {
      auto &[a] = w;
      return std::move(a);
    }
  };

  static inline const uint64_t result =
      unw<uint64_t>::conv(wrap<uint64_t>::w(3));
};
