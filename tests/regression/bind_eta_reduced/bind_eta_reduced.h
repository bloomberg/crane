#pragma once
/// @file
/// Bug: When the continuation of a bind is eta-reduced (just a function
/// variable instead of `fun x => f x`), the bind result is discarded and
/// the function is returned directly instead of being applied.
///
/// Example: `line <- get_line ;; f line` should produce
/// <tt>std::string line = \.\.\.; return f(line);</tt>
/// but Coq eta-reduces `fun line => f line` to just `f`, causing
/// the generated C++ to be
/// `get_line_iife(); return f;`  — WRONG

#include <iostream>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>

struct BindEtaReduced {
  /// Bug case 1: bind with a callback as continuation.
  /// `get_line` is bound, then @p f is applied to the result.
  /// Coq reduces `fun line => f line` to @p f, breaking the bind.
  template <typename F0> static std::string with_line(F0 &&f) {
    std::string _bind_result = []() -> std::string {
      std::string _r;
      std::getline(std::cin, _r);
      return _r;
    }();
    return f(std::move(_bind_result));
  }

  /// Bug case 2: same with a pure callback.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<std::string, F0 &, std::string &&>
  static std::string transform(F0 &&f) {
    std::string line;
    std::getline(std::cin, line);
    return f(std::move(line));
  }

  /// Control case: explicit lambda prevents eta-reduction.
  template <typename F0> static std::string with_line_explicit(F0 &&f) {
    std::string _bind_result = []() -> std::string {
      std::string _r;
      std::getline(std::cin, _r);
      return _r;
    }();
    return f(std::move(_bind_result));
  }
};
