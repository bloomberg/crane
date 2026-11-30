#pragma once
/// @file
/// An inductive whose name matches its enclosing module gets the module's C++
/// namespace renamed out of the way, so the type and the namespace do not
/// collide.  A record does not: its struct is emitted as the module struct
/// itself, and a constant of that record's type then becomes an in-class
/// static data member of the very type being defined, which is incomplete at
/// that point.

#include <cstdint>

struct EponymousRecordOwnType_Mod {
  struct EponymousRecordOwnType {
    uint64_t field;
  };

  static inline const EponymousRecordOwnType default_value =
      EponymousRecordOwnType{UINT64_C(5)};
  static inline const uint64_t answer = default_value.field;
};
