#pragma once
/// @file

#include <stdexcept>
#include <utility>

enum class Unit;
enum class Bool0;
/// unit is a singleton datatype with sole inhabitant `tt`
enum class Unit { TT };
/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool0 { TRUE_, FALSE_ };

struct DependentElimStdexceptProbe {
  enum class Avail { PRESENT, ABSENT };

  template <typename T1> static T1 avail_rect(T1 f, T1 f0, Bool0, Avail a) {
    switch (a) {
    case Avail::PRESENT: {
      return f;
    }
    case Avail::ABSENT: {
      return f0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename T1> static T1 avail_rec(T1 f, T1 f0, Bool0 _x, Avail a) {
    return avail_rect<T1>(std::move(f), std::move(f0), _x, a);
  }

  static void get_present(Avail a);
  static inline const Unit sample = []() {
    get_present(Avail::PRESENT);
    return Unit::TT;
  }();
};
