#pragma once
/// @file
/// Mutable state: references and arrays in the `itree` of a program, run by
/// `run` or `run_global`.
///
/// A program is written against an abstract `Refs`, the type of references and
/// the type of arrays and nothing more, and both runners take it polymorphic in
/// them: `forall R : Refs, itree (stE R V +' E) A`. Inside the program a
/// reference is of an abstract type, so the program cannot look into one, forge
/// one, or return one from the run: `Refs` has no operation, and only the
/// model, `model_refs`, knows that a reference is a location. Extraction maps
/// the reference and array types of every `Refs` to C++, a `std::shared_ptr`
/// and a shared `std::vector`.
///
/// `run` is a local region: in C++ (`run_cpp`) the program has no effect but
/// the store and failure, and running it is a value. `run_global` is the store
/// of a whole program: in C++ (`run_global_cpp`) its other effects `E` (IO,
/// say) stay in the tree. In the model the two are the same, the events of the
/// store interpreted into a state threaded through the events of `E`
/// (`interp`).
///
/// Values of different types share the store through codes: `V c` is the type
/// of the values stored at code `c`, and a value of type `A` is stored at the
/// code a `Code V A` instance gives it, so no operation takes a code argument.
/// `code_const` gives every type its code where all values have one type.

#include "crane_fn.h"
#include <cstdint>
#include <span>
#include <utility>

#include "Datatypes.h"

namespace ST {
/// The types a program sees: references and arrays holding values of a type.
enum class Refs { BUILD_REFS };

/// The elements of @p arr below position @p i, in order, in front of @p acc:
/// read from position `i - 1` down, each consed on, so the loop builds the list
/// in place.
template <typename A>
Datatypes::List<A> read_below(std::span<const A> arr, uint64_t i,
                              const Datatypes::List<A> &acc) {
  Datatypes::List<A> cur_acc = acc;
  while (i != 0) {
    --i;
    cur_acc = Datatypes::List<A>::cons(arr[i], std::move(cur_acc));
  }
  return cur_acc;
}

/// A snapshot of the elements, in order; later writes do not change it.
template <typename A> Datatypes::List<A> array_to_list(std::span<const A> arr) {
  uint64_t n = static_cast<uint64_t>(arr.size());
  return read_below<A>(arr, n, Datatypes::List<A>::nil());
}
} // namespace ST
