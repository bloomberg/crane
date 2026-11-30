#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include <cstdint>
#include <deque>
#include <stdexcept>
#include <utility>

template <typename A, typename P> struct SigT;
struct rgb;
enum class Symbol;
/// FAITHFUL repro of the RESIDUAL parse-a-lot leaf-forward shapes that
/// survived after grammar_tuple_leaf_ctor was fixed (now also fixed).
///
/// grammar_tuple_leaf_ctor covered: a SINGLE leaf forwarded into a
/// single-arg inductive constructor in RETURN position (Json_value::jstring(s),
/// Newick, XML). Two further shapes are exercised here, both in PPM's
/// Triples/Document productions (examples/PPM/Parser/PPM.v), and identically
/// in JSON's Obj production:
///
/// SHAPE A (action of Triples -\> `NAT;NAT;NAT;Triples`):
/// action = fun tup =\> match tup with (x,(y,(z,(tpls,_)))) =\>
/// mkRGB x y z :: tpls end
/// -\> generates rgb{x, y, z} (a single-ctor Record =\> C++ aggregate
/// brace-init) with x,y,z still std::any, NOT in return position (it is
/// the head argument of cons/push_front).
///
/// SHAPE B (predicate of Document): an erased CONTAINER leaf (list rgb) is
/// forwarded into a REAL function whose parameter is a concretely-typed
/// container -- deque\<std::any\> where deque\<rgb\> is expected.
///
/// Fixes:
/// SHAPE A: the RECORD constructor argument path (`record_arg_exprs`,
/// translation.ml) now threads the field's concrete C++ type as the
/// expected type when the argument is an erased (`std::any`) pattern
/// variable, so leaves get a final `any_cast<field>` (mirrors the
/// value-type/variant fix from grammar_tuple_leaf_ctor).
///
/// SHAPE B: forwarding an erased `deque<any>` into a concrete-element
/// `deque<rgb>` parameter of a REAL function now emits the
/// `crane_container_cast<Dst>` runtime helper (crane_fn.h), which unboxes
/// each element -- `std::deque`, unlike Crane's own `List<A>`, has no
/// element-converting ctor.  Applied only when the element was erased
/// WHOLESALE to `std::any` (an opaque/no-args type such as this record);
/// structurally-erased elements (`pair<any,any>`) and inline-custom
/// callees (e.g. `length`'s <tt>\.size()</tt>) keep the erased container.
///
/// This repro mirrors the PPM Triples production faithfully: `tuple (map
/// symbol_semty gamma)` domain (the essential ingredient established in
/// grammar_tuple_leaf_ctor), a single-constructor Record rgb with three
/// scalar fields (=\> aggregate brace-init like rgb_triple), an action doing
/// `mkRGB x y z :: tpls` (SHAPE A), and a predicate forwarding the erased list
/// `tpls` into triples_le_max (SHAPE B). Uses Mapping.DequeList so lists
/// become std::deque, matching the real deque\<any\> vs deque\<rgb\> mismatch.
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

struct rgb {
  uint64_t red;
  uint64_t green;
  uint64_t blue;
};

bool triples_le_max(const std::deque<rgb> &ts, uint64_t m);
enum class Symbol { T, NT };
using production = std::pair<crane::obj, std::deque<Symbol>>;
using production_semty = std::pair<predicate_semty, action_semty>;
using grammar_entry = SigT<production, production_semty>;
[[gnu::used]] inline const std::deque<grammar_entry> entries =
    [](auto _a0, auto _a1) {
      _a1.push_front(_a0);
      return _a1;
    }(
        SigT<std::pair<crane::obj, std::deque<Symbol>>,
             std::pair<crane::obj, crane::obj>>::existt(
            std::make_pair(crane::obj(crane::obj()), [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(Symbol::T, [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(Symbol::T, [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(Symbol::T, [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(Symbol::NT, std::deque<Symbol>{}))))),
            std::make_pair(
                crane::obj(crane_erase_fn([](const auto &tup) {
                  const auto &[x, y0] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
                  const auto &[_, y1] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(y0);
                  const auto &[_, y2] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(y1);
                  const auto &[tpls, _] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(y2);
                  return triples_le_max(crane_container_cast<std::deque<rgb>>(
                      crane::any_cast<std::deque<crane::obj>>(tpls)),
                                        crane::any_cast<uint64_t>(x));
                })),
                crane::obj(crane_erase_fn([](const auto &tup) {
                  const auto &[x, y0] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
                  const auto &[y, y1] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(y0);
                  const auto &[z, y2] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(y1);
                  const auto &[tpls, _] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(y2);
                  return [](auto _a0, auto _a1) {
                    _a1.push_front(_a0);
                    return _a1;
                  }(rgb{crane::any_cast<uint64_t>(x),
                        crane::any_cast<uint64_t>(y),
                        crane::any_cast<uint64_t>(z)},
                    crane::any_cast<std::deque<crane::obj>>(tpls));
                })))),
        [](auto _a0, auto _a1) {
          _a1.push_front(_a0);
          return _a1;
        }(
            SigT<std::pair<crane::obj, std::deque<Symbol>>,
                 std::pair<crane::obj, crane::obj>>::existt(
                std::make_pair(crane::obj(crane::obj()), std::deque<Symbol>{}),
                std::make_pair(
                    crane::obj(
                        crane_erase_fn([](const auto &) { return true; })),
                    crane::obj(crane_erase_fn(
                        [](const auto &) {
                          return std::deque<crane::obj>{};
                        })))),
            std::deque<SigT<std::pair<crane::obj, std::deque<Symbol>>,
                            std::pair<crane::obj, crane::obj>>>{}));
uint64_t num_entries();
