// Copyright 2026 Bloomberg Finance L.P.
// Distributed under the terms of the GNU LGPL v2.1 license.
//
// persistent_array.h — Copy-on-Write persistent array for Crane extraction
//
// Rocq's PrimArray is a persistent data structure: `set` returns a new array
// and leaves the original unchanged. This C++ implementation preserves those
// semantics using a shared_ptr<vector> with copy-on-write (COW).
//
// Persistence guarantee:
//   - set() returns a new persistent_array by value.
//   - The original array is never mutated through the public interface.
//
// COW optimization via ref-qualified overloads:
//   - set(...) const &  — called on lvalues (named variables). ALWAYS deep-
//     copies the vector to guarantee the original is unchanged. This is the
//     safe path that preserves persistent semantics.
//   - set(...) &&       — called on rvalues (temporaries, e.g. chained sets
//     like arr.set(0,x).set(1,y).set(2,z)). When the vector has a single
//     owner (use_count() == 1), it mutates in-place — O(1). This is safe
//     because the temporary is about to be destroyed; no one can observe the
//     mutation through the old handle.
//
//   Crane's mapping of PrimArray.set takes its array (Mapping/Shared.v), so
//   at the array's last use it is passed as an rvalue and the && overload
//   fires: a loop that sets an array it does not keep updates it in place.
//
// Why not immer::flex_vector?
//   - COW is correct, simple, has no external dependencies, and gives O(1)
//     set for the common case (chained/linear use).
//   - If profiling shows O(n) copies are a bottleneck for heavily-branching
//     array usage, immer is a drop-in replacement — same interface, O(log n)
//     persistent set. The extraction directives don't change; only this header
//     would be swapped out.
//
// Index type:
//   All indices are int64_t, matching Crane's int63 extraction (PR #44).

#pragma once
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <utility>
#include <vector>

template<typename T>
class persistent_array {
    std::shared_ptr<std::vector<T>> data_;
    T default_;

    // An array holding `data`, with `def` for its out-of-bounds reads.
    persistent_array(std::shared_ptr<std::vector<T>> data, T def)
        : data_(std::move(data)), default_(std::move(def)) {}

public:
    // PrimArray.max_length: the longest array Rocq's make builds.
    static constexpr int64_t max_length = 4194303;

    // Construct an array of `len` elements, each initialized to `def`.
    // Matches PrimArray.make, which clamps `len` to max_length.
    persistent_array(int64_t len, T def)
        : persistent_array(
              std::make_shared<std::vector<T>>(
                  static_cast<size_t>(len < max_length ? len : max_length), def),
              def)
    {}

    // An array literal, [| e0; ...; en | def |]: the elements, in order,
    // and the default. Longer than max_length, it keeps the first
    // max_length elements, as Rocq cannot build a longer one.
    persistent_array(std::initializer_list<T> elems, T def)
        : persistent_array(
              std::make_shared<std::vector<T>>(
                  elems.begin(),
                  elems.size() < static_cast<size_t>(max_length)
                      ? elems.end()
                      : elems.begin() + max_length),
              std::move(def))
    {}

    // The empty array, its default element value-initialised.  Rocq never
    // builds one; a holder does where it default-constructs its members --
    // an array of arrays keeping its default element, a variant whose first
    // alternative holds an array.
    persistent_array() : persistent_array(std::make_shared<std::vector<T>>(), T{}) {}

    // Read element at index `i`. Returns default_ on out-of-bounds.
    // Matches PrimArray.get (which returns the array's default on OOB).
    T get(int64_t i) const {
        if (i >= 0 && i < static_cast<int64_t>(data_->size()))
            return (*data_)[static_cast<size_t>(i)];
        return default_;
    }

    // The element out-of-bounds reads give. Matches PrimArray.default.
    T default_value() const { return default_; }

    // The element at `i` (default_ out of bounds) in place, not a copy: for
    // a reader that tells elements apart by address (crane::bake's writer).
    const T &ref(int64_t i) const {
        if (i >= 0 && i < static_cast<int64_t>(data_->size()))
            return (*data_)[static_cast<size_t>(i)];
        return default_;
    }

    // Lvalue overload: called on named variables (e.g. arr.set(i, v) where
    // arr is a persistent_array that the caller keeps using afterward).
    // Always deep-copies to preserve the original — this is the core
    // persistence guarantee.
    persistent_array set(int64_t i, T val) const & {
        if (i < 0 || i >= static_cast<int64_t>(data_->size()))
            return *this;  // OOB set is a no-op in Rocq

        // Always deep-copy: the caller still holds `this`, so we must not
        // mutate the shared vector.
        auto new_data = std::make_shared<std::vector<T>>(*data_);
        (*new_data)[static_cast<size_t>(i)] = std::move(val);
        return persistent_array(std::move(new_data), default_);
    }

    // Rvalue overload: called on temporaries (e.g. arr.set(0,x).set(1,y) —
    // the intermediate results are temporaries that no one else can observe).
    // When we are the sole owner, we can mutate in-place — O(1).
    persistent_array set(int64_t i, T val) && {
        if (i < 0 || i >= static_cast<int64_t>(data_->size()))
            return std::move(*this);

        if (data_.use_count() == 1) {
            // Sole owner of a temporary — safe to mutate in-place.
            (*data_)[static_cast<size_t>(i)] = std::move(val);
            return std::move(*this);
        }

        // Shared even though we're a temporary (rare). Deep-copy.
        auto new_data = std::make_shared<std::vector<T>>(*data_);
        (*new_data)[static_cast<size_t>(i)] = std::move(val);
        return persistent_array(std::move(new_data), default_);
    }

    // Number of elements. Matches PrimArray.length.
    int64_t length() const {
        return static_cast<int64_t>(data_->size());
    }

    // Independent deep copy. Matches PrimArray.copy.
    persistent_array copy() const {
        return persistent_array(std::make_shared<std::vector<T>>(*data_), default_);
    }
};
