#pragma once
/// @file

#include "crane_fn.h"
#include <conslist.h>
#include <cstdint>
#include <functional>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>

struct Datatypes {
  template <typename A> static uint64_t length(const crane::list<A> &l);
};

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename U0, typename U1>
    requires crane_convertible<U0, const A &> &&
             crane_convertible<U1, const P &>
  operator SigT<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const P &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }
};

struct ListDef {
  template <typename A, typename B, typename F>
  static crane::list<B> map(F &&f, const crane::list<A> &l);
};

/// A container cast into a callee generic over the element, over a list mapped
/// with a `BoxedComponent` box.
///
/// `val` recurses through `list`, so `list (string * val)` is
/// `crane::list<crane::box<std::pair<std::string, Val>>>` wherever it is
/// written. The predicate below hands an erased `list (string * val)` to
/// `nodupKeys`, a function template over `list (string * A)` whose own
/// declaration never boxes its element (a bare type variable never recurses).
/// The cast that recovers the argument must therefore name the element unboxed,
/// as the declaration does, or template argument deduction fails; the action
/// hands the same leaf to `VAssoc`'s concrete factory, whose cast keeps the
/// box. `run_entry` and `action_size` run both.
struct BoxedElementContainerCast {
  using tuple = crane::obj;

  struct val {
    // TYPES
    struct VAssoc {
      crane::list<crane::box<std::pair<std::string, val>>> a0;
    };

    struct VList {
      crane::list<crane::box<val>> a0;
    };

    struct VNull {};

    struct VStr {
      std::string a0;
    };

    using variant_t = std::variant<VAssoc, VList, VNull, VStr>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    val() {}

    explicit val(VAssoc _v) : v_(std::move(_v)) {}

    explicit val(VList _v) : v_(std::move(_v)) {}

    explicit val(VNull _v) : v_(_v) {}

    explicit val(VStr _v) : v_(std::move(_v)) {}

    static val vassoc(crane::list<crane::box<std::pair<std::string, val>>> a0) {
      return val(VAssoc{std::move(a0)});
    }

    static val vlist(crane::list<crane::box<val>> a0) {
      return val(VList{std::move(a0)});
    }

    static val vnull() { return val(VNull{}); }

    static val vstr(std::string a0) { return val(VStr{std::move(a0)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F, typename G, typename H>
    P val_rec(F &&vAssoc, G &&vList, P vNull, H &&vStr) const {
      return this->template val_rect<P>(vAssoc, vList, std::move(vNull), vStr);
    }

    template <typename P, typename F, typename G, typename H>
      requires std::is_invocable_r_v<
        P, F &, const crane::list<crane::box<std::pair<std::string, val>>> &> &&
               std::is_invocable_r_v<P, G &,
                                     const crane::list<crane::box<val>> &> &&
               std::is_invocable_r_v<P, H &, const std::string &>
    P val_rect(F &&vAssoc, G &&vList, P vNull, H &&vStr) const {
      if (std::holds_alternative<VAssoc>(this->v())) {
        const auto &[l] = std::get<VAssoc>(this->v());
        return vAssoc(l);
      } else if (std::holds_alternative<VList>(this->v())) {
        const auto &[l] = std::get<VList>(this->v());
        return vList(l);
      } else if (std::holds_alternative<VNull>(this->v())) {
        return vNull;
      } else {
        const auto &[s] = std::get<VStr>(this->v());
        return vStr(s);
      }
    }
  };

  template <typename A>
  static bool nodupKeys(const crane::list<std::pair<std::string, A>> &prs) {
    return prs.empty();
  }

  template <typename P> static P terminal_rect(P tSTRING) { return tSTRING; }

  template <typename P> static P terminal_rec(P tSTRING) {
    return terminal_rect<P>(std::move(tSTRING));
  }

  enum class Nonterminal { VALUE, OBJ };

  template <typename P>
  static P nonterminal_rect(P value, P obj, Nonterminal n) {
    switch (n) {
    case Nonterminal::VALUE: {
      return value;
    }
    case Nonterminal::OBJ: {
      return obj;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P nonterminal_rec(P value, P obj, Nonterminal n) {
    return nonterminal_rect<P>(std::move(value), std::move(obj), n);
  }

  using t_semty = crane::obj;
  using nt_semty = crane::obj;

  struct symbol {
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
    symbol() {}

    explicit symbol(T _v) : v_(_v) {}

    explicit symbol(NT _v) : v_(std::move(_v)) {}

    static symbol t() { return symbol(T{}); }

    static symbol nt(Nonterminal a0) { return symbol(NT{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F> P symbol_rec(const P &t, F &&nT) const {
      return this->template symbol_rect<P>(t, nT);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const Nonterminal &>
    P symbol_rect(const P &t, F &&nT) const {
      if (std::holds_alternative<T>(this->v())) {
        return t;
      }
      const auto &[n] = std::get<NT>(this->v());
      return nT(n);
    }
  };

  using symbol_semty = crane::obj;
  using symbols_semty = tuple;
  using production = std::pair<Nonterminal, crane::list<symbol>>;
  using predicate_semty = crane::obj;
  using action_semty = crane::obj;
  using production_semty = std::pair<predicate_semty, action_semty>;
  using grammar_entry = SigT<production, production_semty>;
  static inline const crane::list<grammar_entry> entries = crane::cons(
      SigT<std::pair<Nonterminal, crane::list<symbol>>,
           std::pair<crane::obj, crane::obj>>::existt(
          std::make_pair(
              Nonterminal::VALUE,
              crane::cons(symbol::nt(Nonterminal::OBJ), crane::list<symbol>{})),
          std::make_pair(
              crane::obj(crane_erase_fn([](const auto &tup) {
                const auto &[prs, _] =
                    crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
                return nodupKeys<val>(crane_container_cast<
                    crane::list<std::pair<std::string, val>>>(
                    crane::any_cast<crane::list<crane::obj>>(prs)));
              })),
              crane::obj(crane_erase_fn([](const auto &tup) {
                const auto &[prs, _] =
                    crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
                return val::vassoc(crane_container_cast<
                    crane::list<crane::box<std::pair<std::string, val>>>>(
                    crane::any_cast<crane::list<crane::obj>>(prs)));
              })))),
      crane::cons(
          SigT<std::pair<Nonterminal, crane::list<symbol>>,
               std::pair<crane::obj, crane::obj>>::existt(
              std::make_pair(Nonterminal::VALUE,
                             crane::cons(symbol::t(), crane::list<symbol>{})),
              std::make_pair(
                  crane::obj(crane_erase_fn([](const auto &) { return true; })),
                  crane::obj(crane_erase_fn([](const auto &tup) {
                    const auto &[s, _] =
                        crane::any_cast<std::pair<crane::obj, crane::obj>>(tup);
                    return val::vstr(crane::any_cast<std::string>(s));
                  })))),
          crane::list<SigT<std::pair<Nonterminal, crane::list<symbol>>,
                           std::pair<crane::obj, crane::obj>>>{}));
  [[gnu::used]] static inline const t_semty sample_t = []() {
    return std::string(
        1,
        static_cast<char>((true ? 1 : 0) | (true ? 2 : 0) | (false ? 4 : 0) |
                          (false ? 8 : 0) | (true ? 16 : 0) | (true ? 32 : 0) |
                          (true ? 64 : 0) | (false ? 128 : 0))) +
           std::string();
  }();
  static nt_semty sample_nt(Nonterminal x);
  static symbol_semty sample_symbol(const symbol &s);
  static symbols_semty sample_symbols(const crane::list<symbol> &ys);
  static bool run_entry(const SigT<std::pair<Nonterminal, crane::list<symbol>>,
                                   std::pair<crane::obj, crane::obj>> &e);
  static uint64_t size_of(Nonterminal x, nt_semty v);
  static uint64_t
  action_size(const SigT<std::pair<Nonterminal, crane::list<symbol>>,
                         std::pair<crane::obj, crane::obj>> &e);
  static inline const crane::list<bool> predicates =
      ListDef::map<grammar_entry, bool>(run_entry, entries);
  static inline const crane::list<uint64_t> action_sizes =
      ListDef::map<grammar_entry, uint64_t>(action_size, entries);
};

template <typename A> uint64_t Datatypes::length(const crane::list<A> &l) {
  if (l.empty()) {
    return 0;
  }
  crane::list<A> l_ = l.tail();
  return length<A>(l_) + 1;
}

template <typename A, typename B, typename F>
crane::list<B> ListDef::map(F &&f, const crane::list<A> &l) {
  if (l.empty()) {
    return crane::list<B>{};
  }
  const A &a = l.front();
  crane::list<A> l0 = l.tail();
  return crane::cons(f(a), map<A, B>(f, l0));
}
