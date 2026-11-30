#pragma once
/// @file

#include <concepts>
#include <cstdint>
#include <deque>
#include <utility>

/// A functor's parameter type inside a custom-mapped type: <tt>R\.String</tt>
/// is
/// <tt>list R\.Sigma</tt>, and `list` is a custom.  Extraction carried the type
/// argument <tt>R\.Sigma</tt> among the custom's term arguments too, and the
/// custom's conversion read it as a value -- a callee no callable plan
/// exists for, an anomaly once a missing plan became one.  From ParseALot,
/// whose `Matcher` parameter <tt>R\.Ty\.Sigma</tt> stopped its extraction.
template <typename M>
concept T = requires {
  typename M::Sigma;
  { M::ok(std::declval<typename M::Sigma>()) } -> std::same_as<bool>;
  typename M::String;
};

struct FunctorParamCustomList {
  template <T R> struct Impl {
    static bool all_ok(const std::deque<typename R::Sigma> &s) {
      if (s.empty()) {
        return true;
      } else {
        const typename R::Sigma &x = s.front();
        std::deque<typename R::Sigma> xs =
            std::deque<typename R::Sigma>(s.begin() + 1, s.end());
        return (R::ok(x) && all_ok(std::move(xs)));
      }
    }
  };

  struct Digits {
    using Sigma = uint64_t;
    static bool ok(uint64_t n);
    using String = std::deque<Sigma>;
  };

  using DigitsImpl = Impl<Digits>;
  static bool all_digits(const std::deque<uint64_t> &x0_);
};
