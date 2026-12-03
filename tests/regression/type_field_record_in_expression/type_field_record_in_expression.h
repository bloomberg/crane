#pragma once
/// @file
/// Crane bug: a record with a `Type` field that is used as data only inside an
/// expression stays a C++ concept. Such a record is demoted to a struct when it
/// is used as a value, but demotion is triggered only by a declaration whose
/// type mentions the record -- a constant `algs : list alg` (see
/// `regression/record_with_type_field`). Here the list `natalg; natalg` occurs
/// only inside `result`'s body, so `alg` is still a concept: "use of concept
/// 'alg' requires template arguments".

#include "obj.h"
#include <concepts>
#include <cstdint>
#include <utility>

template <typename I>
concept alg = requires {
  typename I::ty;
  { I::f(std::declval<typename I::ty>()) } -> std::convertible_to<uint64_t>;
} && (requires {
  {
    I::unit_()
  }
  -> std::convertible_to<typename I::ty>;
} || requires {
  {
    I::unit_
  }
  -> std::convertible_to<typename I::ty>;
});

struct TypeFieldRecordInExpression {
  using ty = crane::obj;

  struct natalg {
    using ty = uint64_t;

    static constexpr uint64_t unit_() { return 3; }

    static constexpr uint64_t f(uint64_t x) { return x; }
  };

  static_assert(alg<natalg>);

  template <alg AlgI> static constexpr uint64_t get() {
    return AlgI::f(AlgI::unit_());
  }

  static inline const uint64_t result = 2 + get<natalg>();
};
