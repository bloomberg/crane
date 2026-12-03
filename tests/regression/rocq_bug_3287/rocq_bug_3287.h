#pragma once
/// @file
/// Rocq bug \#3287: extraction of module with logical parts (I,I).
///
/// Extracting the whole module used to fail with "The informative inductive
/// type prod has a Prop instance": `Foo'.foo : True * True` is a proposition
/// only through template-polymorphic `prod` instantiated at `Prop`, and the
/// strict sort computation (`~polyprop:false`) raises on it. Fixed: a
/// declaration's own flag is computed by `declaration_flag` in
/// src/rocq_to_core/extraction.ml, which on that error retries with
/// `~polyprop:true` and erases the declaration whole when it is logical. A use
/// that eliminates `Foo'.foo` into `Type` still reports the error.

/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };

struct RocqBug3287 {
  struct Foo {
    static constexpr Bool_ bar = Bool_::TRUE_;
  };

  struct Foo_ {
    static constexpr Bool_ bar = Bool_::TRUE_;
  };

  static inline const Bool_ bar1 = Foo::bar;
  static inline const Bool_ bar2 = Foo_::bar;
};
