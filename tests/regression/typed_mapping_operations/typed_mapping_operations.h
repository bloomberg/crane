#pragma once
/// @file
/// Operation mappings (`OperationMapping (Ref op)`):
///
/// - `Counter`, an abstract type mapped to `std::int64_t`, used only through
/// operation mappings: pure `Read` operations, one that splices its argument
/// twice (`counter_double`), and an effectful one (`counter_log`).
/// - `combine` splices its second argument twice and its first after it;
/// `ignore_first` ignores its first argument. Called on `tick`s (an operation
/// with an effect), each argument is evaluated once, in source order: each is
/// bound ahead, and the ignored one evaluated as a statement.
/// - `Buffer`, mapped to a copy-counting C++ type passed by `const&`:
/// `buffer_push` takes its buffer (`Take`), so a function passing its parameter
/// there owns it, moves it at its last use and copies it where it is still
/// live; `buffer_size` only reads it (`Read`).
/// - `Cell`, a mutable handle written in place (`Write`): borrowed.
/// - `Box A`, a parametric type: `%stored(element)` in an operation template
/// names the C++ type of the element, found in the type of an argument or of
/// the result, and the erased type parameter takes no argument.
///
/// The diagnostics: an argument list that does not match the retained runtime
/// binders, and `Write` on a read-only type.

#include <cstddef>
#include <cstdint>
#include <memory>
#include <typed_mapping_operations_support.h>
#include <utility>
#include <vector>

struct TypedMappingOperations {
  static uint64_t counted(uint64_t n);
  static std::int64_t doubled(std::int64_t c);
  static uint64_t ordered(uint64_t x, uint64_t y);
  static uint64_t skipped(uint64_t x, uint64_t y);
  static uint64_t skipped_pure(uint64_t x, uint64_t y);
  static uint64_t size_of(const ops_support::buffer &x);
  static ops_support::buffer push_one(ops_support::buffer b);
  static std::pair<ops_support::buffer, uint64_t>
  push_keep(ops_support::buffer b);
  static ops_support::buffer checked_one(ops_support::buffer b);
  static uint64_t poke_twice(const std::shared_ptr<std::int64_t> &c);
  static uint64_t fresh_cell(uint64_t n);
  static bool boxed(uint64_t n, bool b);

  template <typename A> static A box_third(const std::vector<A> &b) {
    return A(b[2]);
  }

  template <typename A>
  static std::vector<A> box_push_one(std::vector<A> b, const A &x) {
    return [&]() -> std::vector<A> {
      std::vector<A> _r;
      _r = std::move(b);
      _r.push_back(A(x));
      return _r;
    }();
  }
};
