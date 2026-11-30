#pragma once
/// @file

#include <memory>
#include <optional>

enum class Player;
enum class Player { BLACK, WHITE };
using cell = std::optional<Player>;

struct AliasSource {
  static cell id_cell(std::optional<Player> c);
  static inline const cell empty_cell = std::optional<Player>();
};

/// Bug: Imported module type aliases are emitted at top level but referenced
/// as nested C++ types in the .cpp file.
///
/// When \`cell\` is defined as a type alias in AliasSource.v and imported here,
/// Crane emits \`using cell = std::optional\<Player\>\` at top level in the .h,
/// but qualifies it as \`AliasSource::cell\` in the .cpp return type.
/// This produces invalid C++ since \`cell\` is not a member of \`AliasSource\`.
const cell entry = AliasSource::id_cell(AliasSource::empty_cell);
