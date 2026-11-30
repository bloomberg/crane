#pragma once
/// @file

#include <cstdint>

struct catalog;

struct Catalog0 {
  static catalog grow(const catalog &c);
};

struct catalog {
  uint64_t size;
};

/// Bug: a record named like its file module loses its name.
///
/// `catalog` is defined in Catalog.v. The header declares it as `struct;`
/// and defines it as <tt>struct { \.\.\. };</tt>, and the functions of `struct
/// Catalog`
/// take `const &c`. The header does not compile.
///
/// The same record inside an explicit `Module Catalog` in one file extracts
/// correctly, as does a record named `catalogue` in Catalog.v.
const uint64_t answer = Catalog0::grow(catalog{UINT64_C(1)}).size;
