#pragma once
/// @file
/// WIP test: bad_any_cast in parser semantic actions.
/// Reproduces the crash in parse-a-lot where Crane-generated code uses
/// any_cast on type-erased semantic values built from dependent pairs.
///
/// The pattern: a type family `sem_ty : tag -> Type` is erased to std::any.
/// Grammar entries use `sigT` to pair productions with semantic actions whose
/// types depend on the production. Crane wraps these in std::any but the
/// cast targets don't match at runtime.

#include "obj.h"
#include <cstdint>
#include <utility>
#include <variant>

#include "Ascii.h"
#include "Datatypes.h"
#include "List.h"
#include "ListDef.h"
#include "Specif.h"
#include "String_.h"

namespace ParserAnyCast {
struct ParserAnyCast {
  /// A tag type with different semantic types per variant
  enum class Tag { A, B };
  using sem_ty = crane::obj;
  /// A grammar entry: dependent pair of tag and its semantic value
  using entry = Specif::SigT<Tag, sem_ty>;

  /// Construct entries
  static const entry &entry_a() {
    static const entry v =
        Specif::template SigT<Tag, crane::obj>::existt(Tag::A, UINT64_C(42));
    return v;
  }

  static const entry &entry_b() {
    static const entry v = Specif::template SigT<Tag, crane::obj>::existt(
        Tag::B,
        String::String::string0(
            Ascii::Ascii::ascii0(false, false, false, true, false, true, true,
                                 false),
            String::String::string0(
                Ascii::Ascii::ascii0(true, false, true, false, false, true,
                                     true, false),
                String::String::string0(
                    Ascii::Ascii::ascii0(false, false, true, true, false, true,
                                         true, false),
                    String::String::string0(
                        Ascii::Ascii::ascii0(false, false, true, true, false,
                                             true, true, false),
                        String::String::string0(Ascii::Ascii::ascii0(
                            true, true, true, true, false, true, true, false),
                                                String::String::emptystring()))))));
    return v;
  }

  /// A function that examines entries via projT1/projT2 — requires correct
  /// any_cast
  static Tag get_tag(const entry &x0_);
  static Datatypes::List<Tag>
  process_entries(const Datatypes::List<Specif::SigT<Tag, crane::obj>> &es);

  static const Datatypes::List<entry> &test_entries() {
    static const Datatypes::List<entry> v =
        Datatypes::template List<entry>::cons(
            entry_a(), Datatypes::template List<entry>::cons(
                           entry_b(), Datatypes::template List<entry>::nil()));
    return v;
  }

  static const Datatypes::List<Tag> &test_result() {
    static const Datatypes::List<Tag> v = process_entries(test_entries());
    return v;
  }

  /// More importantly: a function that uses the dependent second projection,
  /// which requires correct type-erased casting
  static uint64_t get_a_value(const Specif::SigT<Tag, crane::obj> &e);
  static uint64_t
  sum_a_entries(const Datatypes::List<Specif::SigT<Tag, crane::obj>> &es);

  static const uint64_t &test_sum() {
    static const uint64_t v = sum_a_entries(test_entries());
    return v;
  }

  /// Second bug: when a non-uniform type family is erased to std::any,
  /// Crane generates any_cast\<std::any\>(value) for branches that return unit.
  /// This crashes because monostate is stored, not std::any.
  /// Reproduces defLiteral in parse-a-lot's Semantic module.
  enum class Label { NUML, STRL, UNITL };
  /// Non-uniform type family: different types per branch -\> erased to std::any
  using label_sem = crane::obj;

  static const Label &def_label() {
    static const Label v = Label::UNITL;
    return v;
  }

  /// This is the problematic definition: it has type `label_sem UnitL = unit`
  /// and the value `tt`. Crane will generate any_cast\<std::any\>(monostate).
  static const std::monostate &def_literal() {
    static const std::monostate v = std::monostate{};
    return v;
  }

  /// A sigT entry using label_sem — forces actual use of the erased type
  using labeled_entry = Specif::SigT<Label, label_sem>;

  static const labeled_entry &make_default_entry() {
    static const labeled_entry v =
        Specif::template SigT<Label, crane::obj>::existt(def_label(),
                                                         def_literal());
    return v;
  }

  static Label get_entry_label(const labeled_entry &x0_);

  static const Label &test_default_label() {
    static const Label v = get_entry_label(make_default_entry());
    return v;
  }
};
} // namespace ParserAnyCast
