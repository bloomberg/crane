#pragma once
/// @file
/// Rocq bug \#3287: extraction of module with logical parts (I,I).
///
/// Extracting the whole module used to fail with "The informative inductive
/// type prod has a Prop instance": <tt>Foo'\.foo : True * True</tt> is a
/// proposition
/// only through template-polymorphic `prod` instantiated at `Prop`, and the
/// strict sort computation (`~polyprop:false`) raises on it.  Fixed: a
/// declaration's own flag is computed by `declaration_flag` in
/// src/rocq_to_core/extraction.ml, which on that error retries with
/// `~polyprop:true` and erases the declaration whole when it is logical.  A
/// use that eliminates <tt>Foo'\.foo</tt> into `Type` still reports the error.

enum class Bool0;
/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool0 { TRUE_, FALSE_ };

struct RocqBug3287 {
  struct Foo {
    static constexpr Bool0 bar = Bool0::TRUE_;
  };

  struct Foo_ {
    static constexpr Bool0 bar = Bool0::TRUE_;
  };

  static inline const Bool0 bar1 = Foo::bar;
  static inline const Bool0 bar2 = Foo_::bar;
};
