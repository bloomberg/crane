#pragma once
/// @file
/// Crane bug (Ephyra round 37, pre-existing): <tt>ITree\.map f t</tt> where `t`
/// is
/// a mapped effect operation, `get_env`, in tail position.  Expected: `f`
/// applied to the value the operation returns.  Actual: the call is
/// written without its callee, <tt>return \<void, std::optional\<std::string\>,
/// uint64_t\>(\.\.\.)</tt> (clang: expected expression).

#include <crane_itree.h>
#include <cstdint>
#include <cstdlib>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <variant>

struct ITreeMapEffectOperation {
  /// Whether @p name is set: 1 or 0.
  static uint64_t is_set(const std::string &name);
  /// Set @p name, then ask whether it is set.
  static uint64_t set_then_check(const std::string &name);
};
