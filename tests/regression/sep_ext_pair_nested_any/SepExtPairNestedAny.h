#pragma once
/// @file
/// WIP: Pattern-matching on a pair whose outer type is concrete but
/// contains `std::any` in a nested position incorrectly generates
/// `any_cast<pair<any,any>>`.  The pair is concrete at runtime, so
/// the cast throws `bad_any_cast`.
///
/// This mirrors the bug in the parse-a-lot `lex_json` wrapper:
/// - produce returns `option (list token) * bool` where `token = sigT sem_ty`
/// and `sem_ty : nat -> Type` is fixpoint-computed,
/// erasing `sem_ty n` to `std::any` in the second component of `SigT`.
/// - Crane emits `std::pair<std::optional<List<SigT<nat,std::any>>>,bool>`
/// as the concrete return type of produce.
/// - In use_it, the pair match makes `has_tany_in_type` return true
/// for the scrutinee type.  Crane wraps with `any_cast<pair<any,any>>`.
/// At runtime produce returns a concrete pair, not
/// `std::pair<std::any,std::any>`, so the cast throws `bad_any_cast`.
///
/// Root cause: `gen_custom_cpp_case` in translation.ml wraps with
/// `any_cast<pair<any,any>>` when `is_erased_type || has_tany_in_type`
/// is true.  `has_tany_in_type` fires whenever `std::any` appears
/// anywhere in the type tree, even when the outer pair is concrete.
/// The fix should restrict the wrapping to `is_erased_type`.

#include "obj.h"
#include <memory>
#include <optional>
#include <utility>

#include "Datatypes.h"
#include "Specif.h"

namespace SepExtPairNestedAny {
/// A type family indexed by `nat`.  The concrete result type depends
/// on the runtime index, so `sem_ty n` erases to `std::any`.
using sem_ty = crane::obj;
/// A token pairs an index with a value of the corresponding type.
/// The second component of the sigma erases to `std::any` because
/// `sem_ty n` is not statically known.
using token = Specif::SigT<Datatypes::Nat, sem_ty>;
/// Returns a pair whose first component is `option (list token)`.
/// The outer pair is concrete — `option (list token) * bool` maps
/// to `std::pair<std::optional<List<SigT<nat,std::any>>>,bool>`.
/// The `std::any` is nested inside `SigT`, not at the pair level.
[[gnu::used]] inline const std::pair<std::optional<Datatypes::List<token>>,
                                     bool> produce = std::make_pair(
    std::optional<Datatypes::List<Specif::SigT<Datatypes::Nat, crane::obj>>>(),
    true);
/// Extracts the second component via a pair match.  The match
/// scrutinee has type `option (list token) * bool`, which is a
/// concrete pair with `std::any` nested inside.  `has_tany_in_type`
/// fires, Crane wraps the scrutinee with `any_cast<pair<any,any>>`.
/// At runtime produce has type
/// `std::pair<std::optional<List<SigT<nat,std::any>>>,bool>`,
/// not `std::pair<std::any,std::any>`, so the cast throws
/// `bad_any_cast`.
const bool use_it = []() -> bool {
  auto [_, b] = produce;
  return b;
}();
} // namespace SepExtPairNestedAny
