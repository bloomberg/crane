#pragma once
/// @file
/// WIP test: spurious any_cast on concrete pair fields.
/// Reproduces the crash in parse-a-lot's SLLPrediction.sll_final_config,
/// where Crane wraps a concrete pair\<frame, list\<frame\>\> in std::any
/// then casts to pair\<any,any\>, causing bad_any_cast at runtime.
///
/// The key pattern: a Record with a field of type (A * list A),
/// destructured via a nested match on the record constructor.

#include "obj.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

#include "Datatypes.h"

namespace SllPairCast {
struct SllPairCast {
  /// A frame record with a concrete structure
  struct sll_frame {
    std::optional<uint64_t> fr_ret;
    Datatypes::List<uint64_t> fr_suf;
  };

  /// A stack: pair of frame and list of frames
  using sll_stack = std::pair<sll_frame, Datatypes::List<sll_frame>>;

  /// A subparser record with a stack field
  struct sll_subparser {
    Datatypes::List<uint64_t> sll_pred;
    sll_stack sll_stk;
  };

  /// This is the problematic function: deep pattern match on the record
  /// that destructures the pair inside.
  static bool sll_final_config(const sll_subparser &sp);

  /// Test values
  static const bool &test_final() {
    static const bool v = sll_final_config(sll_subparser{
        Datatypes::template List<uint64_t>::cons(
            UINT64_C(1),
            Datatypes::template List<uint64_t>::cons(
                UINT64_C(2), Datatypes::template List<uint64_t>::nil())),
        std::make_pair(sll_frame{std::optional<uint64_t>(),
                                 Datatypes::template List<uint64_t>::nil()},
                       Datatypes::template List<sll_frame>::nil())});
    return v;
  }

  static const bool &test_not_final() {
    static const bool v = sll_final_config(sll_subparser{
        Datatypes::template List<uint64_t>::nil(),
        std::make_pair(
            sll_frame{
                std::make_optional<uint64_t>(UINT64_C(5)),
                Datatypes::template List<uint64_t>::cons(
                    UINT64_C(1), Datatypes::template List<uint64_t>::nil())},
            Datatypes::template List<sll_frame>::cons(
                sll_frame{std::optional<uint64_t>(),
                          Datatypes::template List<uint64_t>::nil()},
                Datatypes::template List<sll_frame>::nil()))});
    return v;
  }
};
} // namespace SllPairCast
