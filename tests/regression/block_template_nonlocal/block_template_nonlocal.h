#pragma once
/// @file
/// BUG: Block template (\%result) IIFE generates `&`() in non-local context.
///
/// When a block template (inline custom with \%result) appears in expression
/// position inside a static inline initializer, gen_block_iife produces
/// `&`() -\> Type { ... }() with a capture default. C++ forbids `&` (or any
/// capture-default) in non-local lambdas (static/namespace scope).
///
/// The fix would be to use []() instead of `&`() in gen_block_iife, since
/// the IIFE body only uses its own local _r variable and global objects
/// (like std::cin).

#include <cstdint>
#include <iostream>

struct BlockTemplateNonlocal {
  /// Block template in pure let binding — compiled to static inline initializer
  /// with an expression-position IIFE.
  /// Generates: static inline const unsigned int x = (`&`() -\> unsigned int {
  /// ... }() + 42u);
  /// Bug: `&` is invalid in non-local lambda. Should be []().
  static inline const uint64_t pure_block_let = ([]() -> uint64_t {
    uint64_t _r;
    std::cin >> _r;
    return _r;
  }()) + UINT64_C(42);
  /// Two pure block templates in same expression
  static inline const uint64_t two_pure_blocks = ([]() -> uint64_t {
    uint64_t _r;
    std::cin >> _r;
    return _r;
  }()) + ([]() -> uint64_t {
    uint64_t _r;
    std::cin >> _r;
    return _r;
  }());
};
