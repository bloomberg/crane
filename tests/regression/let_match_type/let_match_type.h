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
  static P direction_rect(P north, P south, P east, P west, Direction d) {
    switch (d) {
    case Direction::NORTH: {
      return north;
    }
    case Direction::SOUTH: {
      return south;
    }
    case Direction::EAST: {
      return east;
    }
    case Direction::WEST: {
      return west;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P direction_rec(P north, P south, P east, P west, Direction d) {
    return direction_rect<P>(std::move(north), std::move(south),
                             std::move(east), std::move(west), d);
  }

  static std::pair<uint64_t, uint64_t> direction_offset(Direction d);
};
