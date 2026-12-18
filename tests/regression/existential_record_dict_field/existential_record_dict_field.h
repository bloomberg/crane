#pragma once
/// @file
/// Crane bug: a record that packs a type together with a parameterised record
/// of functions over it does not compile. In `Pack nat shN 4`, the field
/// `dict : ShR ty` holds `shN : ShR nat`, whose field is a
/// `crane::fn<uint64_t(uint64_t)>`; with `ty` erased the field's type is
/// `ShR<crane::obj>`, and converting the one into the other needs a
/// `crane::fn<uint64_t(crane::obj)>` built from a
/// `crane::fn<uint64_t(uint64_t)>`, a conversion that does not exist.
/// `regression/record_with_type_field` covers a function field directly in the
/// packing record, not one nested in a parameterised record.

#include "crane_fn.h"
#include <cstdint>

struct ExistentialRecordDictField {
  template <typename A> struct ShR {
    crane::fn<uint64_t(A)> sh;

    // ACCESSORS
    template <typename U>
      requires crane_convertible<U, const A &>
    operator ShR<U>() const {
      return {crane_convert<crane::fn<uint64_t(U)>>(sh)};
    }
  };

  static inline const ShR<uint64_t> shN =
      ShR<uint64_t>{[](uint64_t n) { return n; }};

  struct packed {
    ShR<crane::obj> dict;
    crane::obj val;
  };

  using ty = crane::obj;
  static uint64_t shp(const packed &p);
  static inline const uint64_t result = shp(packed{shN, UINT64_C(4)});
};
