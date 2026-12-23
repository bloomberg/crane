#pragma once
/// @file

#include <type_traits>
#include <variant>

/// `unit` is a singleton datatype with sole inhabitant `tt`.
enum class Unit { TT };

struct Lib {
  template <typename A>
  static void f(std::conditional_t<true, std::monostate, A> _x);
};

struct M {
  template <typename A>
  static void use(std::conditional_t<true, std::monostate, A> b) {
    Lib::f<A>(b);
  }
};

template <typename A> void Lib::f(std::conditional_t<true, std::monostate, A>) {
}
