#pragma once
/// @file

#include "crane_variant.h"
#include "shared_variant.h"
#include <cstddef>
#include <cstdint>
#include <utility>

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    crane::shared_box<List<A>> l;
  };

  using variant_t = crane::shared_variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
  }

  static List<A> cons_crane_reuse(List<A> _tok, A a, List<A> l) {
    auto _alt =
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))};
    if (_tok.v_.try_reuse(std::move(_alt))) {
      return _tok;
    }
    return List<A>(Cons{std::move(_alt)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = crane::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: a generated program, shrunk by ephyra and reduced by hand.
///
/// Under Reuse and SharedVariant, a polymorphic non-tail local fixpoint
/// building a list of lists fails the ownership check under CRANE_CHECK_IR=1:
/// "frame save: a let a frame machine resumes at is generated saving its frame
/// otherwise than it was before". The match's reuse arm generates the branch,
/// and the let in it, again under the arm's plan, which owns what the shared
/// arm borrows; the save at that let now records what both move.
struct ReuseSharedPolyFrameSave {
  template <typename A> static List<List<A>> f(const A &) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto k = crane::immortal(
        List<List<A>>::cons(List<A>::nil(), List<List<A>>::nil()));
    auto go_impl = [](auto &_self_go, List<List<A>> l,
                      List<List<A>> acc) -> List<List<A>> {
      // Reuse the matched cell in place when this is its only owner; otherwise
      // rebuild.
      if (l.v().index() == 1) {
        if (l.v().unique()) {
          List<A> e =
              std::move(crane::get<typename List<List<A>>::Cons>(l.v_mut()).a);
          List<List<A>> rest =
              std::move(*crane::get<typename List<List<A>>::Cons>(l.v_mut()).l);
          List<List<A>> rv =
              _self_go(_self_go, std::move(rest), std::move(acc));
          return List<List<A>>::cons_crane_reuse(std::move(l), std::move(e),
                                                 std::move(rv));
        }
        if (crane::holds_alternative<typename List<List<A>>::Nil>(l.v())) {
          return acc;
        } else {
          const auto &[e, rest] =
              crane::get<typename List<List<A>>::Cons>(l.v());
          List<List<A>> rv = _self_go(_self_go, *rest, std::move(acc));
          return List<List<A>>::cons(e, std::move(rv));
        }
      } else {
        if (crane::holds_alternative<typename List<List<A>>::Nil>(l.v())) {
          return acc;
        } else {
          const auto &[e, rest] =
              crane::get<typename List<List<A>>::Cons>(l.v());
          List<List<A>> rv = _self_go(_self_go, *rest, std::move(acc));
          return List<List<A>>::cons(e, std::move(rv));
        }
      }
    };
    List<List<A>> l0 = k;
    List<List<A>> acc0 = k;
    return go_impl(go_impl, std::move(l0), std::move(acc0));
  }

  static inline const uint64_t t = f<uint64_t>(UINT64_C(1)).length();
};
