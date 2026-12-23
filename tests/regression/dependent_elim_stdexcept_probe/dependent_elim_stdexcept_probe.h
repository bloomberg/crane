#pragma once
/// @file

#include "obj.h"
#include <stdexcept>
#include <utility>

/// `unit` is a singleton datatype with sole inhabitant `tt`.
enum class Unit { TT };
/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };

struct DependentElimStdexceptProbe {
  enum class Avail { PRESENT, ABSENT };

  template <typename P>
  static P avail_rect(P present, P absent, Bool_, Avail a) {
    switch (a) {
    case Avail::PRESENT: {
      return present;
    }
    case Avail::ABSENT: {
      return absent;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P avail_rec(P present, P absent, Bool_ _x, Avail a) {
    return avail_rect<P>(std::move(present), std::move(absent), _x, a);
  }

  static void get_present(Avail a);
  static inline const Unit sample = []() {
    get_present(Avail::PRESENT);
    return Unit::TT;
  }();
};
