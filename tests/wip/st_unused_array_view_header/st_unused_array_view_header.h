#pragma once
/// @file
/// Crane bug (Ephyra round 37, pre-existing): a function whose array
/// parameter it never uses takes the array's read view, `std::span<const
/// uint64_t>`, but nothing else in the unit touches an array, so the
/// header never includes `<span>`.  Expected: the header includes what
/// the signatures it writes spell.  Actual: clang, no template named
/// `span` in namespace `std`.

#include "crane_fn.h"
#include "obj.h"
#include <crane_itree.h>
#include <cstdint>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>

template <typename Err> struct ExceptE;
struct Err;

/// Throw exceptions of type `Err`.
template <typename Err> struct ExceptE {
  // DATA
  Err a0;

  // ACCESSORS
  ExceptE<Err> clone() const { return {a0}; }

  template <typename CraneU> operator ExceptE<CraneU>() const {
    return {[&]() -> CraneU {
      if constexpr (crane_convertible<CraneU, const Err &>) {
        return crane_convert<CraneU>(a0);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }

  // CREATORS
  static ExceptE<Err> Throw_(Err a0) { return {std::move(a0)}; }
};

/// The payload of a runtime failure: its message.
struct Err {
  // DATA
  std::string x;

  // ACCESSORS
  Err clone() const { return {x}; }

  // CREATORS
  static Err error(std::string x) { return {std::move(x)}; }
};

struct StUnusedArrayViewHeader {
  /// Reads @p p; `q` is not used.
  static uint64_t g1(const uint64_t *p, std::span<const uint64_t> _x0,
                     uint64_t i);
};
