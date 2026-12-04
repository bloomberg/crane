#pragma once
/// @file
/// Crane bug, found adding a sorter to qedb (its `Backend/Scalar.v` used the
/// inductive `scalar` of `IR/Syntax.v`): a file module named like an inductive
/// of another file (`Scalar` and `scalar`) has its struct written as one with
/// the inductive, `Scalar::scalar`, where the inductive is written, and so
/// ahead of `using reg = ...;`, which the module's `load` returns:
/// `error: unknown type name 'reg'`. Two relatives: a file module named like a
/// record (`Point` and `point`) was planned to hold the record, which is
/// written with no wrapper ("planned but not printed" anomaly), and
/// `Cell.get : cell -> idx`, `idx` an alias of the file module `Cell`, was made
/// a method of `cell` naming `idx` ahead of its declaration.
///
/// Fixed: a wrapper module whose declarations name an alias written after the
/// inductive gives way and is written as a struct of its own, `Scalar_Mod`
/// (`Core_plan.Structure.give_way_to_late_aliases`); a record is never in a
/// wrapper struct (`Unit_plan.Cpp_state.in_unmerged_wrapper`); and a function
/// naming an alias of its own wrapper module is not made a method
/// (`Core_plan.Method_registry.register_methods_for_epon`).

#include <cstdint>
#include <variant>

struct point;

struct Point {
  static uint64_t getx(const point &p);
  static uint64_t sum(uint64_t n0, uint64_t m0);
};

/// The types of `file_module_named_like_inductive`: inductives `scalar` and
/// `cell`, a record `point` and an alias `reg`.
struct Scalar {
  // DATA
  uint64_t a0;

  // ACCESSORS
  Scalar clone() const { return {a0}; }

  // CREATORS
  static Scalar scol(uint64_t a0) { return {a0}; }
};

using reg = uint64_t;

struct point {
  uint64_t px;
  uint64_t py;
};

struct Cell {
  // DATA
  uint64_t a0;

  // ACCESSORS
  Cell clone() const { return {a0}; }

  // CREATORS
  static Cell cell0(uint64_t a0) { return {a0}; }
};

using idx = uint64_t;

struct Cell_Mod {
  static idx get(const Cell &c);
};

struct Scalar_Mod {
  static reg load(const Scalar &s);
};

struct FileModuleNamedLikeInductive {
  static reg use(const Scalar &s);
  static inline const uint64_t m = use(Scalar::scol(3));
  static inline const uint64_t n = Point::getx(point{4, 5}) + Point::sum(1, 2) +
                                   Cell_Mod::get(Cell::cell0(6));
};
