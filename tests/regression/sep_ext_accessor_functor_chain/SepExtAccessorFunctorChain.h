#pragma once
/// @file
/// A nullary constant of a functor, reached through a chain of functor
/// applications across files, under separate extraction.
///
/// `PredFn` (Pred.v) defines `empty_cache`, which C++ writes as a Meyers
/// accessor (`static const cache &empty_cache()`): a value of a type that
/// mentions the functor's parameter.  `SoundFn` (Sound.v) applies `PredFn`
/// as `SLLP`; `ParserFn` here applies `SoundFn` as `SLLS` and reads
/// `empty_cache` through <tt>SLLS\.SLLP</tt>. Reduced from ParseALot's
/// Parser.h,
/// where `SLLPC::SLLPEF::SLLS::SLLP::empty_cache` is read the same way.
///
/// Expected: compiles; `result = 3`.
///
/// Fixed: the use was written `SLLS::SLLP::empty_cache`, without the
/// call ("reference to type 'const cache' could not bind to an lvalue of
/// type 'const cache \&()'").  Whether a reference is an accessor is asked
/// of the module that defines it, found by resolving applications along
/// its path; `SLLS` resolved to `SoundFn`, and <tt>SoundFn\.SLLP</tt>, itself
/// an
/// application of `PredFn`, was not resolved again.

#include <cstdint>

#include "Pred.h"
#include "Sound.h"

namespace SepExtAccessorFunctorChain {
template <Pred::T D> struct ParserFn {
  using SLLS = Sound::template SoundFn<D>;

  constexpr static uint64_t run(uint64_t n) {
    return n + SLLS::SLLP::size(SLLS::SLLP::empty_cache());
  }
};

struct N {
  using t = uint64_t;
};

using P = ParserFn<N>;
const uint64_t result = P::run(UINT64_C(3));
} // namespace SepExtAccessorFunctorChain
