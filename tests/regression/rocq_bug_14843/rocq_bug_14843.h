#pragma once
/// @file

#include "fn.h"

/// `unit` is a singleton datatype with sole inhabitant `tt`.
enum class Unit { TT };

struct RocqBug14843 {
  struct r {
    crane::fn<Unit(Unit)> f1;
    crane::fn<Unit(Unit)> f2;
  };

  struct r_ {
    crane::fn<Unit(Unit)> f1_;
    crane::fn<Unit(Unit)> f2_;
  };

  struct M {
    static void f1();
    static void f2();
    static inline const r cf = r{
        [](const Unit &) {
          f1();
          return Unit::TT;
        },
        [](const Unit &) {
          f2();
          return Unit::TT;
        }};
    static void f1_();
    static void f2_();
    static inline const r_ cf_ = r_{
        [](const Unit &) {
          f1_();
          return Unit::TT;
        },
        [](const Unit &) {
          f2_();
          return Unit::TT;
        }};
  };
};
