#pragma once
/// @file

#include "crane_fn.h"
#include <cstdint>
#include <stdexcept>

struct SPropTest {
  template <typename P> static P sFalse_rect() {
    throw std::logic_error("absurd case");
  }

  template <typename T1> static const T1 &sFalse_rec() {
    static const T1 v = [](crane::obj) { return sFalse_rect<T1>(); };
    return v;
  }

  template <typename A> struct Box {
    A box_value;

    // ACCESSORS
    template <typename U>
      requires crane_convertible<U, const A &>
    operator Box<U>() const {
      return {[&]() -> U {
        if constexpr (crane_convertible<U, const A &>) {
          return crane_convert<U>(box_value);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }
  };

  static uint64_t guarded_pred(uint64_t n);
  static uint64_t safe_div(uint64_t x, uint64_t y);
  static inline const uint64_t test_guarded = guarded_pred(5);
  static constexpr uint64_t test_box = 42;
  static inline const uint64_t test_div = safe_div(10, 3);
};
