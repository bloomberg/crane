#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include <cstdint>
#include <deque>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A, typename P> struct SigT;
struct elt;
struct rec;
enum class Nonterminal;
struct Symbol;
/// Reproduced the compile error the extracted C++ PPM parser hits after the
/// grammar_action_pairlist_crash fix:
///
/// PPM.h: no viable conversion from 'deque\<std::any\>' to
/// 'deque\<rgb_triple\>'
///
/// A semantic ACTION that constructs a RECORD (aggregate) whose field type is a
/// concrete-element list (e.g. ppm_value's `triples : list rgb_triple`)
/// forwards
/// an erased list leaf (`nt_semty Triples`, boxed at runtime as
/// std::deque\<std::any\>) straight into that field. Crane used to emit a plain
/// std::any_cast\<std::deque\<std::any\>\>(std::any_cast\<std::deque\<std::any\>\>(ts))
/// with NO crane_container_cast, so the erased std::deque\<std::any\> could not
/// convert to the record field's concrete std::deque\<elt\>.
///
/// The earlier fix added crane_container_cast only for the
/// inductive-constructor
/// FACTORY path (e.g. json_value's JList/JAssoc factories, `gen_and_wrap` in
/// translation.ml); the RECORD / aggregate-construction path (<tt>mkRec \.\.\.
/// ts</tt>,
/// `record_arg_exprs`) was not covered. Fixed by extracting the factory path's
/// container-cast logic into a shared helper, `container_cast_erased_field` in
/// translation.ml, and calling it from both the constructor/factory path and
/// the
/// record/aggregate path. This mirrors PPM's <tt>Document -\> \.\.\. NT
/// Triples</tt>
/// production whose action is `mkPPMValue w h m ts`.
using tuple = crane::obj;
using symbols_semty = tuple;
using predicate_semty = crane::obj;
using action_semty = crane::obj;

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename CraneU0, typename CraneU1>
  operator SigT<CraneU0, CraneU1>() const {
    return {[&]() -> CraneU0 {
              if constexpr (crane_convertible<CraneU0, const A &>) {
                return crane_convert<CraneU0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> CraneU1 {
              if constexpr (crane_convertible<CraneU1, const P &>) {
                return crane_convert<CraneU1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }
};

/// Concrete element type, like rgb_triple.
struct elt {
  uint64_t a;
  uint64_t b;
};

/// Record with a concrete-element list field, like ppm_value's `triples`.
struct rec {
  std::deque<elt> items;
};

enum class Nonterminal { DOC, ITEMS };

struct Symbol {
  // TYPES
  struct T {};

  struct NT {
    Nonterminal a0;
  };

  using variant_t = std::variant<T, NT>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Symbol() {}

  explicit Symbol(T _v) : v_(_v) {}

  explicit Symbol(NT _v) : v_(std::move(_v)) {}

  static Symbol t() { return Symbol(T{}); }

  static Symbol nt(Nonterminal a0) { return Symbol(NT{a0}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

using production = std::pair<Nonterminal, std::deque<Symbol>>;
using production_semty = std::pair<predicate_semty, action_semty>;
using grammar_entry = SigT<production, production_semty>;
[[gnu::used]] inline const std::deque<grammar_entry> entries =
    [](auto _a0, auto _a1) {
      _a1.push_front(_a0);
      return _a1;
    }(
        SigT<std::pair<Nonterminal, std::deque<Symbol>>,
             std::pair<crane::obj, crane::obj>>::existt(
            std::make_pair(Nonterminal::DOC, [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(Symbol::nt(Nonterminal::ITEMS), std::deque<Symbol>{})),
            std::make_pair(
                crane::obj(crane_erase_fn([](const auto &tup) {
                  const auto &[_, _] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
                  return true;
                })),
                crane::obj(crane_erase_fn([](const auto &tup) {
                  const auto &[ts, _] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
                  return rec{crane_container_cast<std::deque<elt>>(
                      crane::any_cast<std::deque<crane::obj>>(ts))};
                })))),
        [](auto _a0, auto _a1) {
          _a1.push_front(_a0);
          return _a1;
        }(
            SigT<std::pair<Nonterminal, std::deque<Symbol>>,
                 std::pair<crane::obj, crane::obj>>::existt(
                std::make_pair(Nonterminal::ITEMS, std::deque<Symbol>{}),
                std::make_pair(
                    crane::obj(
                        crane_erase_fn([](const auto &) { return true; })),
                    crane::obj(crane_erase_fn(
                        [](const auto &) {
                          return std::deque<crane::obj>{};
                        })))),
            [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(
                SigT<std::pair<Nonterminal, std::deque<Symbol>>,
                     std::pair<crane::obj, crane::obj>>::existt(
                    std::make_pair(Nonterminal::ITEMS, [](auto _a0, auto _a1) {
                      _a1.push_front(_a0);
                      return _a1;
                    }(Symbol::t(), [](auto _a0, auto _a1) {
                      _a1.push_front(_a0);
                      return _a1;
                    }(Symbol::nt(Nonterminal::ITEMS), std::deque<Symbol>{}))),
                    std::make_pair(
                        crane::obj(
                            crane_erase_fn([](const auto &) { return true; })),
                        crane::obj(crane_erase_fn([](const auto &tup) {
                          const auto &[n, y] = crane::any_cast<
                              std::pair<crane::obj, crane::obj>>(tup);
                          const auto &[ts, _] = crane::any_cast<
                              std::pair<crane::obj, crane::obj>>(y);
                          return [](auto _a0, auto _a1) {
                            _a1.push_front(_a0);
                            return _a1;
                          }(elt{crane::any_cast<uint64_t>(n),
                                crane::any_cast<uint64_t>(n)},
                            crane::any_cast<std::deque<crane::obj>>(ts));
                        })))),
                std::deque<SigT<std::pair<Nonterminal, std::deque<Symbol>>,
                                std::pair<crane::obj, crane::obj>>>{})));
uint64_t num_entries();
