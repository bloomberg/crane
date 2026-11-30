#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <deque>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

enum class Unit;
struct Nat;
template <typename A, typename B> struct Prod;
template <typename A, typename P> struct SigT;
enum class Sym;
using semty = crane::obj;
/// unit is a singleton datatype with sole inhabitant `tt`
enum class Unit { TT };

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O.
/// Numbers in nat can be denoted using a decimal notation;
/// e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(crane::shared_child_slot<Nat> a0) { return Nat(S{a0.take()}); }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// `prod A B`, written `A * B`, is the product of `A` and `B`;
/// the pair `pair A B a b` of `a` and `b` is abbreviated `(a,b)`
template <typename A, typename B> struct Prod {
  // DATA
  A a0;
  B a1;

  // ACCESSORS
  Prod<A, B> clone() const { return {a0, a1}; }

  template <typename CraneU0, typename CraneU1>
  operator Prod<CraneU0, CraneU1>() const {
    return {[&]() -> CraneU0 {
              if constexpr (crane_convertible<CraneU0, const A &>) {
                return crane_convert<CraneU0>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> CraneU1 {
              if constexpr (crane_convertible<CraneU1, const B &>) {
                return crane_convert<CraneU1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static Prod<A, B> pair(A a0, B a1) { return {std::move(a0), std::move(a1)}; }
};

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

/// Regression test (now fixed).  Minimal, standalone reproduction of a Crane
/// erasure bug found while parsing real JSON with the extracted C++ LL parser
/// (rocq-parse-a-lot): JSON's grammar has a nonterminal `Obj` (and `Pairs`) of
/// type `list (string * json_value)`, built by two productions:
/// - a "cons" production: `pr :: prs`
/// - a "nil" production (empty right-hand side): []
/// Both productions' actions live together in a *heterogeneous* list
/// (a `list (sigT (fun sym => unit -> semty sym))`, mirroring the parser's
/// grammar_entry list, where each entry's action return type depends on
/// which nonterminal symbol it belongs to). Because the codomain varies
/// per entry, Crane erases every action's return value to `std::any`.
///
/// The bug: for `list (nat * nat)`-typed actions, the "cons" case (built from
/// concrete pair values) stayed concretely typed (`std::deque<Prod<Nat,Nat>>`)
/// while the "nil" case ([], whose element type is already opaque in the ML
/// annotation) erased to `std::deque<Prod<std::any,std::any>>` -- a different
/// C++ type for the *same* Coq type. Any caller that `std::any_cast`s the nil
/// case's value using the shape established by the cons case (as JSON's parser
/// does) got a `std::bad_any_cast` at runtime.
///
/// The fix (in <tt>src/translation\.ml</tt>): a lambda stored into an abstract
/// type-variable constructor field (the predicate `P` of `sigT A P`,
/// instantiated to the value-dependent action type `unit -> semty s`) now has
/// its body generated with `wrap_for_any_param` set (see
/// `field_stores_erased_fn_value`).  That flag makes the body's list/pair/
/// record producers deep-erase to a single canonical C++ representation
/// (`std::deque<std::any>`, each element a `std::any` holding a
/// `Prod<std::any,std::any>`), so the cons and nil productions of the same
/// nonterminal agree and a single `any_cast` shape works for both.
///
/// Two supporting changes were needed: (1) plain value-type constructors
/// (like the regular `Prod` struct -- `prod` is not custom-extracted here)
/// now erase their factory type arguments under `wrap_for_any_param`, mirroring
/// the custom-list element erasure; and (2) the erasure uses a
/// namespace-collapsing helper so a namespaced leaf like `Nat` becomes plain
/// `std::any` rather than the malformed `typename Nat::std::any` the shared
/// `erase_type_to_any` would produce.
///
/// The directly-callable top_cons_action/top_nil_action copies keep their
/// concrete `std::deque<Prod<Nat,Nat>>` type: their return type is declared
/// concretely (`list (nat*nat)`), so no value-dependent erasure applies.
enum class Sym { TOPSYM, PAIRSYM, PAIRSSYM };
const std::deque<SigT<Sym, crane::fn<semty(Unit)>>> entries =
    [](auto _a0, auto _a1) {
      _a1.push_front(_a0);
      return _a1;
    }(
        SigT<Sym, crane::fn<semty(Unit)>>::existt(Sym::PAIRSYM, [](Unit) {
          return Prod<crane::obj, crane::obj>::pair(
              Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))),
              Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))));
        }),
        [](auto _a0, auto _a1) {
          _a1.push_front(_a0);
          return _a1;
        }(
            SigT<Sym, crane::fn<crane::obj(Unit)>>::existt(
                Sym::PAIRSSYM, [](Unit) {
                  return [](auto _a0, auto _a1) {
                    _a1.push_front(_a0);
                    return _a1;
                  }(crane::obj(Prod<crane::obj, crane::obj>::pair(
                        Nat::s(Nat::o()), Nat::s(Nat::s(Nat::o())))),
                    [](auto _a0, auto _a1) {
                      _a1.push_front(_a0);
                      return _a1;
                    }(crane::obj(Prod<crane::obj, crane::obj>::pair(
                        Nat::s(Nat::s(Nat::s(Nat::o()))),
                        Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))),
                      std::deque<crane::obj>{}));
                }),
            [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(
                SigT<Sym, crane::fn<crane::obj(Unit)>>::existt(
                    Sym::PAIRSSYM,
                    [](Unit) { return std::deque<crane::obj>{}; }),
                [](auto _a0, auto _a1) {
                  _a1.push_front(_a0);
                  return _a1;
                }(
                    SigT<Sym, crane::fn<crane::obj(Unit)>>::existt(
                        Sym::TOPSYM, [](Unit) {
                          return [](auto _a0, auto _a1) {
                            _a1.push_front(_a0);
                            return _a1;
                          }(crane::obj(
                                Prod<crane::obj, crane::obj>::pair(
                                    Nat::s(Nat::s(Nat::s(Nat::s(
                                        Nat::s(Nat::s(Nat::s(Nat::o()))))))),
                                    Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(
                                        Nat::s(Nat::s(Nat::s(Nat::o())))))))))),
                            std::deque<crane::obj>{});
                        }),
                    [](auto _a0, auto _a1) {
                      _a1.push_front(_a0);
                      return _a1;
                    }(
                        SigT<Sym, crane::fn<crane::obj(Unit)>>::existt(
                            Sym::TOPSYM,
                            [](Unit) { return std::deque<crane::obj>{}; }),
                        std::deque<SigT<Sym,
                                        crane::fn<crane::obj(Unit)>>>{})))));
/// Directly-callable copies of the two `TOPSYM`-shaped actions, so the C++
/// test driver can invoke the "cons" and "nil" cases individually and
/// observe the mismatched erased shapes.
std::deque<Prod<Nat, Nat>> top_cons_action();
std::deque<Prod<Nat, Nat>> top_nil_action();
