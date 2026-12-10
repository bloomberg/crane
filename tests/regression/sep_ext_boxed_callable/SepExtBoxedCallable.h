#pragma once
/// @file
/// Boxed callables read in a later file than the one that stores them. Nothing
/// in this file sees how they were boxed, so a read at a concrete two-argument
/// signature has no producer to inspect: a callable is recovered by the
/// tolerant caster whenever the signature read differs from the one a boxed
/// callable is stored under, so the read is right whatever stored it. Each read
/// here is through the dependent pair or the record field, directly, through a
/// local and passed to a function taking the signature.
///
/// The pair's type is in `Specif`, extracted to a file of its own. This file
/// destructures the pair without writing its type, so it does not name
/// `Specif`; generation planned the file as naming it, which CRANE_CHECK_IR
/// reported ("written files").

#include "crane_fn.h"
#include <cstdint>
#include <functional>
#include <type_traits>
#include <utility>
#include <variant>

#include "BoxedProducer.h"

namespace SepExtBoxedCallable {
template <typename F>
  requires std::is_invocable_r_v<uint64_t, F &, uint64_t &, uint64_t &>
uint64_t app2(F &&g, uint64_t x, uint64_t x0) {
  return g(x, x0);
}

[[gnu::used]] inline const uint64_t direct = []() {
  const auto &_sv = BoxedProducer::adder;
  const auto &[x, n] = _sv;
  if (x) {
    return crane::any_cast<uint64_t>(
        crane::any_cast<crane::fn<crane::obj(crane::obj)>>(
            crane::any_cast<crane::fn<crane::obj(crane::obj)>>(n)(UINT64_C(1)))(
            UINT64_C(2)));
  } else {
    return crane::any_cast<uint64_t>(n);
  }
}();
[[gnu::used]] inline const uint64_t passed_via_let = []() {
  const auto &_sv = BoxedProducer::adder;
  const auto &[x, n] = _sv;
  if (x) {
    crane::fn<uint64_t(uint64_t, uint64_t)> g =
        crane_any_cast<crane::fn<uint64_t(uint64_t, uint64_t)>>(n);
    return app2(std::move(g), 3, 4);
  } else {
    return crane::any_cast<uint64_t>(n);
  }
}();
[[gnu::used]] inline const uint64_t passed_via_field = []() {
  bool tag0 = BoxedProducer::held.tag;
  crane::obj n = BoxedProducer::held.payload;
  if (tag0) {
    return app2(crane_any_cast<crane::fn<uint64_t(uint64_t, uint64_t)>>(n), 5,
                6);
  } else {
    return crane::any_cast<uint64_t>(n);
  }
}();
const std::pair<std::pair<uint64_t, uint64_t>, uint64_t> results =
    std::make_pair(std::make_pair(direct, passed_via_let), passed_via_field);
} // namespace SepExtBoxedCallable
