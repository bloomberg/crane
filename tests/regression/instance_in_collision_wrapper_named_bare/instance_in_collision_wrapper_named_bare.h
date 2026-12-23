#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

/// The class whose instances are resolved implicitly.
template <typename I, typename A>
concept Dec = requires {
  { I::dec(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<bool>;
};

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

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[p] = *s;
      auto _cell = S(nullptr);
      Nat &_node = _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                          : _root.emplace(std::move(_cell));
      _write = &std::get<S>(_node.v_mut()).a0;
      cur = p.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// An inductive whose capitalised C++ name is `Ident`. It is declared here, in
/// a file other than `AstLike`, so that `AstLike`'s child module `Ident`
/// collides with it. That collision is what turns `AstLike` into a wrapper
/// struct, which is the whole point of the test.
struct Ident {
  // TYPES
  struct Global {
    Nat n;
  };

  struct Local {
    Nat n;
  };

  using variant_t = std::variant<Global, Local>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Ident() {}

  explicit Ident(Global _v) : v_(std::move(_v)) {}

  explicit Ident(Local _v) : v_(std::move(_v)) {}

  static Ident global(Nat n) { return Ident(Global{std::move(n)}); }

  static Ident local(Nat n) { return Ident(Local{std::move(n)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct PeanoNat {
  static bool eqb(const Nat &n, const Nat &m);
};

struct Lookup {
  template <typename DecI, typename K, typename V>
    requires Dec<DecI, K>
  static std::optional<V> assoc(const K &k, const List<std::pair<K, V>> &l);
};

struct AstLike {
  struct Raw_id {
    // TYPES
    struct Name {
      Nat n;
    };

    struct Anon {
      Nat n;
    };

    using variant_t = std::variant<Name, Anon>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Raw_id() {}

    explicit Raw_id(Name _v) : v_(std::move(_v)) {}

    explicit Raw_id(Anon _v) : v_(std::move(_v)) {}

    static Raw_id name(Nat n) { return Raw_id(Name{std::move(n)}); }

    static Raw_id anon(Nat n) { return Raw_id(Anon{std::move(n)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    Nat describe() const {
      if (std::holds_alternative<Name>(this->v())) {
        const auto &[n] = std::get<Name>(this->v());
        if (AstLike::eq(n, n)) {
          return n;
        }
        return Nat::o();
      } else {
        const auto &[n] = std::get<Anon>(this->v());
        return n;
      }
    }

    bool raw_id_eqb(const AstLike::Raw_id &b) const {
      if (std::holds_alternative<Name>(this->v())) {
        const auto &[n] = std::get<Name>(this->v());
        if (std::holds_alternative<Anon>(b.v())) {
          return false;
        } else {
          const auto &[m] = std::get<Name>(b.v());
          return PeanoNat::eqb(n, m);
        }
      } else {
        const auto &[n] = std::get<Anon>(this->v());
        if (std::holds_alternative<Name>(b.v())) {
          return false;
        } else {
          const auto &[m] = std::get<Anon>(b.v());
          return PeanoNat::eqb(n, m);
        }
      }
    }
  };

  static bool eq(const Nat &n, const Nat &m);

  /// A file-level instance, a sibling of the colliding child. It is emitted
  /// inside the wrapper struct along with everything else this file declares,
  /// and a use of it from another file must say so.
  struct eq_dec_raw_id {
    static bool dec(AstLike::Raw_id a, AstLike::Raw_id b) {
      return a.raw_id_eqb(std::move(b));
    }
  };

  static_assert(Dec<eq_dec_raw_id, AstLike::Raw_id>);
  /// The control. Two arguments, so it is not methodified onto a datatype; it
  /// stays a member of the wrapper struct exactly as the instance does, and it
  /// is named from the same use site. It must come out qualified.
  static Nat combine(const Nat &n, Nat m);
};

/// Forces `ident` into the extracted unit, so that its C++ name `Ident` is
/// there for `AstLike`'s child module to collide with.
Ident to_ident(const AstLike::Raw_id &k);
/// `assoc` resolves `Dec raw_id` implicitly to `AstLike.eq_dec_raw_id` and
/// passes it as a template argument. `describe` names the same file explicitly,
/// at the same site, and is the control.
std::pair<Nat, std::optional<Nat>>
find(const AstLike::Raw_id &k, const List<std::pair<AstLike::Raw_id, Nat>> &l);
std::pair<Ident, std::pair<Nat, std::optional<Nat>>>
both(const AstLike::Raw_id &k, const List<std::pair<AstLike::Raw_id, Nat>> &l);
/// Instance and control side by side in one statement.
std::pair<Nat, std::optional<Nat>>
both_at_one_site(const AstLike::Raw_id &k,
                 const List<std::pair<AstLike::Raw_id, Nat>> &l);

template <typename DecI, typename K, typename V>
  requires Dec<DecI, K>
std::optional<V> Lookup::assoc(const K &k, const List<std::pair<K, V>> &l) {
  if (std::holds_alternative<typename List<std::pair<K, V>>::Nil>(l.v())) {
    return std::optional<V>();
  }
  const auto &[p, rest] = std::get<typename List<std::pair<K, V>>::Cons>(l.v());
  const auto &[k_, v] = p;
  return DecI::dec(k, k_) ? std::make_optional<V>(v)
                          : assoc<DecI, K, V>(k, *rest);
}
