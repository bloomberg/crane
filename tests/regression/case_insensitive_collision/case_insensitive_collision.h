#pragma once
/// @file

#include <cstdint>
#include <utility>

/// Crane capitalises an inductive's name to form its C++ type, so the inductive
/// `bar` and the definition `Bar` both want to be `Bar`. The generated code
/// then has to say `enum Bar` to name the type at all, and the two are
/// indistinguishable at the use site.
struct CaseInsensitiveCollision {
  static constexpr uint64_t foo = 1;
  static constexpr uint64_t Foo = 2;
  enum class Bar { B1, B2 };

  template <typename P> static P bar_rect(P b1, P b2, Bar b) {
    switch (b) {
    case Bar::B1: {
      return b1;
    }
    case Bar::B2: {
      return b2;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P bar_rec(P b1, P b2, Bar b) {
    return bar_rect<P>(std::move(b1), std::move(b2), b);
  }

  static uint64_t Bar0(Bar b);
  static inline const uint64_t run = foo + Foo + Bar0(Bar::B2);
};
