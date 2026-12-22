#pragma once
/// @file
/// `list_directory` where the list type is written `List::list`: under
/// `Set Crane Reuse` and `Set Crane SharedVariant`, with `List.rev` in the
/// program. The operation's C++ names no list type of its own. Expected:
/// `t = 1`, the folder exists.

#include "crane_variant.h"
#include "shared_variant.h"
#include <crane_list.h>
#include <cstddef>
#include <cstdint>
#include <filesystem>
#include <string>
#include <string_view>
#include <system_error>
#include <utility>

struct ListDirectoryListModuleName {
  static uint64_t t();
};

struct List {
  /// Polymorphic lists and some operations.
  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a;
      crane::shared_box<typename List::template list<A>> l;
    };

    using variant_t = crane::shared_variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    list() {}

    explicit list(Nil _v) : v_(_v) {}

    explicit list(Cons _v) : v_(std::move(_v)) {}

    static typename List::template list<A> nil() {
      return typename List::template list<A>(Nil{});
    }

    static typename List::template list<A> cons(A a, List::list<A> l) {
      return typename List::template list<A>(
          Cons{std::move(a),
               crane::shared_box<typename List::template list<A>>::make(
                   std::move(l))});
    }

    static typename List::template list<A>
    cons_crane_reuse(typename List::template list<A> _tok, A a,
                     List::list<A> l) {
      auto _alt = Cons{std::move(a),
                       crane::shared_box<typename List::template list<A>>::make(
                           std::move(l))};
      if (_tok.v_.try_reuse(std::move(_alt))) {
        return _tok;
      }
      return typename List::template list<A>(Cons{std::move(_alt)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A> static List::list<A> rev(List::list<A> l);
};

struct Datatypes {
  /// Concatenation of two lists.
  template <typename A>
  static List::list<A> app(List::list<A> l, List::list<A> m);
};

template <typename A>
List::list<A> Datatypes::app(List::list<A> l, List::list<A> m) {
  // Reuse the matched cell in place when this is its only owner; otherwise
  // rebuild.
  if (l.v().index() == 1) {
    if (l.v().unique()) {
      A a = std::move(crane::get<typename List::list<A>::Cons>(l.v_mut()).a);
      List::list<A> l1 =
          std::move(*crane::get<typename List::list<A>::Cons>(l.v_mut()).l);
      return List::list<A>::cons_crane_reuse(
          std::move(l), std::move(a), app<A>(std::move(l1), std::move(m)));
    }
    if (crane::holds_alternative<typename List::list<A>::Nil>(l.v())) {
      return m;
    } else {
      const auto &[a, l1] = crane::get<typename List::list<A>::Cons>(l.v());
      return List::list<A>::cons(a, app<A>(*l1, std::move(m)));
    }
  } else {
    if (crane::holds_alternative<typename List::list<A>::Nil>(l.v())) {
      return m;
    } else {
      const auto &[a, l1] = crane::get<typename List::list<A>::Cons>(l.v());
      return List::list<A>::cons(a, app<A>(*l1, std::move(m)));
    }
  }
}

template <typename A> List::list<A> List::rev(List::list<A> l) {
  if (crane::holds_alternative<typename List::list<A>::Nil>(l.v())) {
    return List::list<A>::nil();
  }
  const auto &[x, l_] = crane::get<typename List::list<A>::Cons>(l.v());
  return Datatypes::app<A>(rev<A>(*l_),
                           List::list<A>::cons(x, List::list<A>::nil()));
}
