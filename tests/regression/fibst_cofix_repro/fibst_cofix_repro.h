#pragma once
/// @file

#include <crane_itree.h>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <variant>

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {};

struct FibstCofixReproTests {
  static uint64_t fibst_repro(uint64_t x0_);
};

/// Reproduces a version of fibST in STtest.v.  It recurses without
/// end by construction: @p n is not decremented on each recursive call.
/// The test checks that the divergence is a constant-stack loop.
///
/// Extraction used to fail with "a type mapped to nothing reached the
/// printer: ST.Event".  Three defects: the section's `Let`s are `let`s at
/// the head of the body, and `db_from_rel_context` numbered them as type
/// variables, so the annotation of `go` named no variable of the
/// declaration and seeded nothing; a `let cofix` was not seeded from its
/// annotation at all (only a `let fix` was); and seeding opened every
/// `Unknown` of an annotation to a meta, including the argument the
/// unapplied family <tt>ST\.Event \.\.\. +' exceptE Err</tt> is eta-expanded
/// at,
/// which nothing solves.  The open metas generalised into type variables
/// of `go`'s own, so `go` was lifted to a template whose call spelled the
/// skipped <tt>ST\.Event</tt>. Then, generated in place,
/// <tt>Core_plan\.Closures</tt>
/// took `go` to escape, as a cofixpoint's body is suspended -- but a
/// cofixpoint into a monad generated as sequencing is not.
uint64_t fibst_repro(uint64_t n);
