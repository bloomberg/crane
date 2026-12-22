#pragma once
/// @file
/// A type abbreviation with parameters whose body mentions `itree`,
/// `st S A := S -> itree ioE (S * A)`, is declared in C++ like any other alias,
/// and used by its name. Expected: `t` prints "xx" and answers 5.

#include "fn.h"
#include <cstdint>
#include <iostream>
#include <utility>
#include <variant>

struct EffectTypeAbbreviationUndeclared {
  template <typename S, typename A> using st = crane::fn<std::pair<S, A>(S)>;
  [[gnu::used]] static inline const st<uint64_t, std::monostate> tick =
      [](uint64_t s) {
        std::cout << "x";
        return std::make_pair(s + 1, std::monostate{});
      };
  static uint64_t t();
};
