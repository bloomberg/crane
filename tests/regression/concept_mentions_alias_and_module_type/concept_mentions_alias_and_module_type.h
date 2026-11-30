#pragma once
/// @file
/// Crane bug: a concept hoisted to the top of the file names types that are
/// declared further down, and two kinds of name cannot be rescued by the
/// forward declarations that precede it.
///
/// Hoisting a file-scope concept to the top is correct for most of what a
/// concept mentions: the body of a `requires` expression is unevaluated, so
/// a plain mention is satisfied by a forward declaration, and those are
/// already emitted first.  Two kinds are not.
///
/// - A `using` alias has no forward declaration in C++ at all.  Name is
/// one, and the concept spells it in the result of show.
/// - A name used {e qualified} -- `Coll::bag` -- needs the definition and
/// not a declaration, because a member is being looked up in it.  A module
/// is emitted as a struct and is not forward-declared at all, so this one
/// has neither.
///
/// Expected: the concept follows every name it cannot merely have declared.
/// Actual:   error: use of undeclared identifier 'Name'
/// error: use of undeclared identifier 'Coll'
/// plus the four wrecked diagnostics behind those two.
///
/// Seen in Vellvm as three referents across 21 concepts -- the aliases
/// `DString` and `memM`, and `List` used as <tt>List::list\<\.\.\.\></tt> --
/// accounting
/// for 10 direct diagnostics and 7 wrecked `expected` diagnostics behind
/// them.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

enum class Bool0;
struct Nat;
struct showNat;

/// Named qualified by the concept, so a forward declaration will not do.
struct Coll {
  template <typename A> struct bag {
    // TYPES
    struct Nil {};

    struct Cons {
      A a0;
      std::shared_ptr<bag<A>> a1;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    bag() {}

    explicit bag(Nil _v) : v_(_v) {}

    explicit bag(Cons _v) : v_(std::move(_v)) {}

    template <typename CraneU>
    bag(const bag<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename bag<CraneU>::Nil>(_other.v())) {
              return Nil{};
            } else {
              const auto &[a0, a1] =
                  std::get<typename bag<CraneU>::Cons>(_other.v());
              return Cons{
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const CraneU &>) {
                      return crane_convert<A>(a0);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  (a1 ? std::make_shared<bag<A>>(crane_convert<bag<A>>(*a1))
                      : nullptr)};
            }
          }()) {}

    static bag<A> nil() { return bag<A>(Nil{}); }

    static bag<A> cons(A a0, crane::shared_child_slot<bag<A>> a1) {
      return bag<A>(Cons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~bag() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<bag<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<bag<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    bag(const bag &) = default;
    bag &operator=(const bag &) = default;
    bag(bag &&) = default;
    bag &operator=(bag &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };
};

/// An alias, which is the kind of declaration C++ cannot forward-declare.
using Name = Coll::bag<Nat>;
template <typename I, typename A>
concept Show = requires {
  { I::show(std::declval<A>()) } -> std::convertible_to<Name>;
  { I::tag(std::declval<A>()) } -> std::convertible_to<Coll::bag<Bool0>>;
};
/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool0 { TRUE_, FALSE_ };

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

struct showNat {
  static Name show(Nat n) {
    return Coll::template bag<Nat>::cons(std::move(n),
                                         Coll::template bag<Nat>::nil());
  }

  static Coll::bag<Bool0> tag(Nat) {
    return Coll::template bag<Bool0>::cons(Bool0::TRUE_,
                                           Coll::template bag<Bool0>::nil());
  }
};

static_assert(Show<showNat, Nat>);

struct ConceptMentionsAliasAndModuleType {
  static inline const Name run =
      showNat::show(Nat::s(Nat::s(Nat::s(Nat::o()))));
};
