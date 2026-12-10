#pragma once
/// @file
/// An effectful function of a module's eponymous inductive is a method of that
/// inductive's struct. Its result bound and never read must still run it: the
/// effect test took a method call as free of effects where a plain call of the
/// same function was not, and Dead_stores dropped the call with the variable.

#include "saturating.h"
#include <cstdint>
#include <iostream>
#include <numeric>
#include <string>
#include <string_view>
#include <type_traits>
#include <variant>

struct MethodEffectDropped {
  struct Counter {
    struct counter {
      // DATA
      uint64_t a0;

      // ACCESSORS
      counter clone() const { return {a0}; }

      // CREATORS
      static counter make(uint64_t a0) { return {a0}; }

      template <typename P, typename F>
        requires std::is_invocable_r_v<P, F &, const uint64_t &>
      P counter_rect(F &&make) const {
        const auto &[n] = *this;
        return make(n);
      }

      template <typename P, typename F> P counter_rec(F &&make) const {
        return this->template counter_rect<P>(make);
      }

      /// Prints its label and answers the counter's value.
      uint64_t announce(const std::string &label) const {
        const auto &[n] = *this;
        std::cout << label << '\n';
        return n;
      }
    };
  };

  /// The same as a plain function.
  static uint64_t announce_plain(const std::string &label,
                                 const Counter::counter &c);
  static void unused_method(const Counter::counter &c);
  static void unused_plain(const Counter::counter &c);
  static uint64_t ordered(const Counter::counter &c);
};
