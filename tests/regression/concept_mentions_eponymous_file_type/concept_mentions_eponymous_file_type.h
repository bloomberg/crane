#pragma once
/// @file
/// A hoisted concept spells an inductive that is printed inside a file module's
/// struct, which C++ gives no way to forward-declare.
///
/// `list` is declared in `Datatypes`, but once a function from the Stdlib file
/// `List` is extracted -- `nth_error` here -- that file becomes `struct List`,
/// and `list` is printed inside it as its eponymous type, `List::list<A>`. The
/// concept prerequisites travel with the concept
/// (`tests/regression/concept_mentions_alias_and_module_type`), and they reach
/// `DList` and `DString` here, but the struct that `List::list` names is not
/// one of them: it stays where the file prints it, below the concept.
///
/// Expected: `struct List`, and what its own body needs (`Nat`), precedes the
/// aliases and the concept. Actual: error: use of undeclared identifier 'List'
/// at
/// `template <typename a> using DList = std::function<List::list<a>(List::list<a>)>;`.
///
/// Without `nth_error` there is no `struct List`, `list` prints as the
/// forward-declared `List<A>`, and everything compiles. Seen in Vellvm at
/// install \#15 (1109cc29d), where the same wrapper blocks the whole header
/// from parsing.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

/// `nat` is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in `nat` can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`.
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

struct List {
  /// Polymorphic lists and some operations.
  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a;
      std::shared_ptr<typename List::template list<A>> l;
    };

    using variant_t = std::variant<Nil, Cons>;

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

    static typename List::template list<A>
    cons(A a, crane::shared_child_slot<typename List::template list<A>> l) {
      return typename List::template list<A>(Cons{std::move(a), l.take()});
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v)
          -> std::shared_ptr<typename List::template list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->l);
          }
        }
        return nullptr;
      };
      std::shared_ptr<typename List::template list<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    list(const list &) = default;
    list &operator=(const list &) = default;
    list(list &&) = default;
    list &operator=(list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A>
  static std::optional<A> nth_error(const List::list<A> &l, const Nat &n);
};

template <typename A> using DList = crane::fn<List::list<A>(List::list<A>)>;
using DString = DList<bool>;
template <typename I, typename A>
concept DShow = requires {
  { I::dshow(std::declval<A>()) } -> std::convertible_to<DString>;
  { I::dlist(std::declval<A>()) } -> std::convertible_to<List::list<Nat>>;
};

struct dshowNat {
  static DString dshow(Nat) {
    return [](const List::list<bool> &l) {
      return List::list<bool>::cons(true, l);
    };
  }

  static List::list<Nat> dlist(Nat n) {
    return List::list<Nat>::cons(std::move(n), List::list<Nat>::nil());
  }
};

static_assert(DShow<dshowNat, Nat>);

struct ConceptMentionsEponymousFileType {
  static inline const List::list<bool> run = dshowNat::dshow(
      Nat::s(Nat::s(Nat::s(Nat::o()))))(List::list<bool>::nil());
  static inline const List::list<Nat> run2 =
      dshowNat::dlist(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))));
  static inline const std::optional<Nat> run3 = List::nth_error<Nat>(
      dshowNat::dlist(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))),
      Nat::o());
};

template <typename A>
std::optional<A> List::nth_error(const List::list<A> &l, const Nat &n) {
  if (std::holds_alternative<Nat::O>(n.v())) {
    if (std::holds_alternative<typename List::list<A>::Nil>(l.v())) {
      return std::optional<A>();
    } else {
      const auto &[x, _] = std::get<typename List::list<A>::Cons>(l.v());
      return std::make_optional<A>(x);
    }
  } else {
    const auto &[n0] = std::get<Nat::S>(n.v());
    if (std::holds_alternative<typename List::list<A>::Nil>(l.v())) {
      return std::optional<A>();
    } else {
      const auto &[_, l_] = std::get<typename List::list<A>::Cons>(l.v());
      return nth_error<A>(*l_, *n0);
    }
  }
}
