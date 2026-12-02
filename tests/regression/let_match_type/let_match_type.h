#pragma once
/// @file
/// Tests for let-binding match expressions. Targets the type inference of
/// variables that hold match results.

#include <cstdint>
#include <iostream>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <utility>

struct LetMatchType {
  /// 1. let-bound bool match returning nat
  static uint64_t let_match_nat(bool b);
  /// 2. let-bound nat match returning string — TRIGGERS std::any bug
  static std::string let_match_string(uint64_t n);
  /// 3. let-bound option match
  static uint64_t let_match_option(std::optional<uint64_t> o);
  /// 4. let-bound nested bool match
  static uint64_t let_nested_bool(bool a, bool b);
  /// 5. Multiple let-bound matches
  static uint64_t multi_let_match(bool a, bool b);
  /// 6. let-bound match used in function argument
  static uint64_t let_match_in_arg(uint64_t n);
  /// 7. let-bound match in monadic context
  static std::string let_match_monadic(bool b);
  /// 8. let-bound match of custom type
  enum class Direction { NORTH, SOUTH, EAST, WEST };

  template <typename P>
  static P direction_rect(P f, P f0, P f1, P f2, Direction d) {
    switch (d) {
    case Direction::NORTH: {
      return f;
    }
    case Direction::SOUTH: {
      return f0;
    }
    case Direction::EAST: {
      return f1;
    }
    case Direction::WEST: {
      return f2;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P direction_rec(P f, P f0, P f1, P f2, Direction d) {
    return direction_rect<P>(std::move(f), std::move(f0), std::move(f1),
                             std::move(f2), d);
  }

  static std::pair<uint64_t, uint64_t> direction_offset(Direction d);
};
