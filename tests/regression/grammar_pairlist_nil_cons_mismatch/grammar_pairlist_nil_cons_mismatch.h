#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <deque>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A, typename P> struct SigT;
struct Ascii;
struct String;
struct val;
enum class Terminal;
enum class Nonterminal;
struct Symbol;
/// Reproduces a std::bad_any_cast thrown by the extracted C++ JSON parser on
/// ANY non-empty object (e.g. {"a":1}), while {} succeeds. Root cause: for a
/// nonterminal typed `list (string * T)` (JSON's `Pairs`), the NIL production
/// (`Pairs, []` -\> []) and the CONS production (`Pairs, [COMMA; Pair; Pairs]`
/// -\> pr :: prs) erase to two DIFFERENT runtime container shapes:
///
/// nil emits: std::deque\<std::pair\<std::any, std::any\>\>{} (* concrete-pair
/// elements *)
/// cons emits: std::deque\<std::any\>{ any(pr), ... } (* any-wrapped elements
/// *)
///
/// The consuming action (`Obj`'s `pr :: prs` -\> `jassoc prs`) always unwraps
/// via the CONS shape:
/// crane_container_cast\<deque\<pair\<string,Val\>\>\>(
/// any_cast\<deque\<pair\<any,any\>\>\>(
/// any_cast\<deque\<pair\<any,any\>\>\>(prs)))
/// which matches the NIL production's shape exactly (so {} works) but throws
/// std::bad_any_cast whenever the actual runtime value came from the CONS
/// production instead (any non-empty object).
///
/// This is a narrower recurrence of the earlier obj_nil_erasure_mismatch bug:
/// that fix aligned nil/cons erasure for PLAIN-element lists (`list T`), but a
/// list whose element type is itself a PAIR/tuple (`list (T1 * T2)`) still
/// hits the same nil/cons shape mismatch.
///
/// Mirrors JSON.v's:
/// Obj -\> `T LEFT_BRACE; NT Pair; NT Pairs; T RIGHT_BRACE`, action: pr :: prs
/// Obj   -\> `T LEFT_BRACE; T RIGHT_BRACE`, action: []
/// Pairs -\> `T COMMA; NT Pair; NT Pairs`, action: pr :: prs
/// Pairs -\> [], action: []
/// Pair  -\> `T STRING; T COLON; T NAT`, action: (s, v)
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

/// Definition of ascii character as a 8 bits constructor
struct Ascii {
  // DATA
  bool a0;
  bool a1;
  bool a2;
  bool a3;
  bool a4;
  bool a5;
  bool a6;
  bool a7;

  // ACCESSORS
  Ascii clone() const { return {a0, a1, a2, a3, a4, a5, a6, a7}; }

  // CREATORS
  static Ascii ascii0(bool a0, bool a1, bool a2, bool a3, bool a4, bool a5,
                      bool a6, bool a7) {
    return {a0, a1, a2, a3, a4, a5, a6, a7};
  }
};

/// Implementation of string as list of ascii characters
struct String {
  // TYPES
  struct EmptyString {};

  struct String0 {
    Ascii a0;
    std::shared_ptr<String> a1;
  };

  using variant_t = std::variant<EmptyString, String0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  String() {}

  explicit String(EmptyString _v) : v_(_v) {}

  explicit String(String0 _v) : v_(std::move(_v)) {}

  static String emptystring() { return String(EmptyString{}); }

  static String string0(Ascii a0, crane::shared_child_slot<String> a1) {
    return String(String0{std::move(a0), a1.take()});
  }

  // MANIPULATORS
  ~String() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<String> {
      if (auto *_alt = std::get_if<String0>(&_v)) {
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a1);
        }
      }
      return nullptr;
    };
    std::shared_ptr<String> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  String(const String &) = default;
  String &operator=(const String &) = default;
  String(String &&) = default;
  String &operator=(String &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct val {
  std::deque<std::pair<String, uint64_t>> pairs;
};

enum class Terminal { LBRACE, RBRACE, COMMA, COLON, STR, NAT };
enum class Nonterminal { DOC, OBJ, PAIR, PAIRS };

struct Symbol {
  // TYPES
  struct T {
    Terminal a0;
  };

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

  explicit Symbol(T _v) : v_(std::move(_v)) {}

  explicit Symbol(NT _v) : v_(std::move(_v)) {}

  static Symbol t(Terminal a0) { return Symbol(T{a0}); }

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
            }(Symbol::nt(Nonterminal::OBJ), std::deque<Symbol>{})),
            std::make_pair(
                crane::obj(crane_erase_fn([](const auto &) { return true; })),
                crane::obj(crane_erase_fn([](const auto &tup) {
                  const auto &[prs, _] =
                      crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
                  return val{crane_container_cast<
                      std::deque<std::pair<String, uint64_t>>>(
                      crane::any_cast<std::deque<crane::obj>>(prs))};
                })))),
        [](auto _a0, auto _a1) {
          _a1.push_front(_a0);
          return _a1;
        }(
            SigT<std::pair<Nonterminal, std::deque<Symbol>>,
                 std::pair<crane::obj, crane::obj>>::existt(
                std::make_pair(Nonterminal::OBJ, [](auto _a0, auto _a1) {
                  _a1.push_front(_a0);
                  return _a1;
                }(Symbol::t(Terminal::LBRACE), [](auto _a0, auto _a1) {
                  _a1.push_front(_a0);
                  return _a1;
                }(Symbol::nt(Nonterminal::PAIR), [](auto _a0, auto _a1) {
                  _a1.push_front(_a0);
                  return _a1;
                }(Symbol::nt(Nonterminal::PAIRS), [](auto _a0, auto _a1) {
                  _a1.push_front(_a0);
                  return _a1;
                }(Symbol::t(Terminal::RBRACE), std::deque<Symbol>{}))))),
                std::make_pair(
                    crane::obj(
                        crane_erase_fn([](const auto &) { return true; })),
                    crane::obj(crane_erase_fn([](const auto &tup) {
                      const auto &[_, y0] =
                          crane::any_cast<std::pair<crane::obj, crane::obj>>(
                              tup);
                      const auto &[pr, y1] = crane::any_cast<
                          std::pair<crane::obj, crane::obj>>(y0);
                      const auto &[prs, y2] = crane::any_cast<
                          std::pair<crane::obj, crane::obj>>(y1);
                      const auto &[_, _] = crane::any_cast<
                          std::pair<crane::obj, crane::obj>>(y2);
                      return [](auto _a0, auto _a1) {
                        _a1.push_front(_a0);
                        return _a1;
                      }(crane_any_cast<std::pair<String, uint64_t>>(pr),
                        crane::any_cast<std::deque<crane::obj>>(prs));
                    })))),
            [](auto _a0, auto _a1) {
              _a1.push_front(_a0);
              return _a1;
            }(
                SigT<std::pair<Nonterminal, std::deque<Symbol>>,
                     std::pair<crane::obj, crane::obj>>::existt(
                    std::make_pair(Nonterminal::OBJ, [](auto _a0, auto _a1) {
                      _a1.push_front(_a0);
                      return _a1;
                    }(Symbol::t(Terminal::LBRACE), [](auto _a0, auto _a1) {
                      _a1.push_front(_a0);
                      return _a1;
                    }(Symbol::t(Terminal::RBRACE), std::deque<Symbol>{}))),
                    std::make_pair(
                        crane::obj(
                            crane_erase_fn([](const auto &) { return true; })),
                        crane::obj(crane_erase_fn([](const auto &) {
                          return std::deque<crane::obj>{};
                        })))),
                [](auto _a0, auto _a1) {
                  _a1.push_front(_a0);
                  return _a1;
                }(
                    SigT<std::pair<Nonterminal, std::deque<Symbol>>,
                         std::pair<crane::obj, crane::obj>>::existt(
                        std::make_pair(
                            Nonterminal::PAIRS,
                            [](auto _a0, auto _a1) {
                              _a1.push_front(_a0);
                              return _a1;
                            }(Symbol::t(Terminal::COMMA),
                              [](auto _a0, auto _a1) {
                                _a1.push_front(_a0);
                                return _a1;
                              }(Symbol::nt(Nonterminal::PAIR),
                                [](auto _a0, auto _a1) {
                                  _a1.push_front(_a0);
                                  return _a1;
                                }(Symbol::nt(Nonterminal::PAIRS),
                                  std::deque<Symbol>{})))),
                        std::make_pair(
                            crane::obj(crane_erase_fn(
                                [](const auto &) { return true; })),
                            crane::obj(crane_erase_fn([](const auto &tup) {
                              const auto &[_, y0] = crane::any_cast<
                                  std::pair<crane::obj, crane::obj>>(tup);
                              const auto &[pr, y1] = crane::any_cast<
                                  std::pair<crane::obj, crane::obj>>(y0);
                              const auto &[prs, _] = crane::any_cast<
                                  std::pair<crane::obj, crane::obj>>(y1);
                              return [](auto _a0, auto _a1) {
                                _a1.push_front(_a0);
                                return _a1;
                              }(crane_any_cast<std::pair<String, uint64_t>>(pr),
                                crane::any_cast<std::deque<crane::obj>>(prs));
                            })))),
                    [](auto _a0, auto _a1) {
                      _a1.push_front(_a0);
                      return _a1;
                    }(
                        SigT<std::pair<Nonterminal, std::deque<Symbol>>,
                             std::pair<crane::obj, crane::obj>>::existt(
                            std::make_pair(Nonterminal::PAIRS,
                                           std::deque<Symbol>{}),
                            std::make_pair(
                                crane::obj(crane_erase_fn(
                                    [](const auto &) { return true; })),
                                crane::obj(crane_erase_fn([](const auto &) {
                                  return std::deque<crane::obj>{};
                                })))),
                        [](auto _a0, auto _a1) {
                          _a1.push_front(_a0);
                          return _a1;
                        }(
                            SigT<std::pair<Nonterminal, std::deque<Symbol>>,
                                 std::pair<crane::obj, crane::obj>>::existt(
                                std::make_pair(
                                    Nonterminal::PAIR,
                                    [](auto _a0, auto _a1) {
                                      _a1.push_front(_a0);
                                      return _a1;
                                    }(Symbol::t(Terminal::STR),
                                      [](auto _a0, auto _a1) {
                                        _a1.push_front(_a0);
                                        return _a1;
                                      }(Symbol::t(Terminal::COLON),
                                        [](auto _a0, auto _a1) {
                                          _a1.push_front(_a0);
                                          return _a1;
                                        }(Symbol::t(Terminal::NAT),
                                          std::deque<Symbol>{})))),
                                std::make_pair(
                                    crane::obj(crane_erase_fn(
                                        [](const auto &) { return true; })),
                                    crane::obj(
                                        crane_erase_fn([](const auto &tup) {
                                          const auto &[s, y] =
                                              crane::any_cast<std::pair<
                                                  crane::obj, crane::obj>>(tup);
                                          const auto &[_, y1] =
                                              crane::any_cast<std::pair<
                                                  crane::obj, crane::obj>>(y);
                                          const auto &[n, _] =
                                              crane::any_cast<std::pair<
                                                  crane::obj, crane::obj>>(y1);
                                          return std::make_pair(
                                              crane::any_cast<String>(s),
                                              crane::any_cast<uint64_t>(n));
                                        })))),
                            std::deque<
                                SigT<std::pair<Nonterminal, std::deque<Symbol>>,
                                     std::pair<crane::obj,
                                               crane::obj>>>{}))))));
uint64_t num_entries();
