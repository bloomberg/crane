#pragma once
/// @file
/// Regression (Ephyra round 37): <tt>ITree\.map f t</tt> where `t` is a mapped
/// effect operation, `get_env`, in tail position. <tt>ITree\.map</tt> was
/// skipped,
/// so the call was written without its callee (<tt>return \<void,
/// \.\.\.\>(\.\.\.)</tt>,
/// clang: expected expression); an erased tree's <tt>ITree\.map</tt> is now `f`
/// applied to the result.

#include <crane_itree.h>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

struct ITreeMapEffectOperation {
  /// Whether @p name is set: 1 or 0.
  static uint64_t is_set(const std::string &name);
  /// Set @p name, then ask whether it is set.
  static uint64_t set_then_check(const std::string &name);
};
