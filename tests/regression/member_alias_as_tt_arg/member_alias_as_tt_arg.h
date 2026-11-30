#pragma once
/// @file
/// A dependent member alias passed as a template template argument keeps its
/// `template` disambiguator.
///
/// `stateT S M A` is `S -> M (A * S)`, i.e. a type constructor built out of
/// another one, which Crane spells as an alias template taking a template
/// template parameter:
///
/// template \<typename S, template \<typename\> class M, typename A\>
/// using stateT = std::function\<M\<std::pair\<A, S\>\>(S)\>;
///
/// run takes a `Monad M` instance, whose carrier reaches the body as the
/// member alias `_tcI0::m`.  Passing that member into stateT must read
///
/// run(stateT\<T2, _tcI0::template m, Nat\> step, const T2 \&s)
///
/// because a dependent name is assumed not to be a template until `template`
/// says otherwise (<tt>temp\.names</tt>/5) -- and an argument list, which would
/// normally settle it, is exactly what this position does not carry.  Without
/// the keyword clang rejects the argument as "not a class template or type
/// alias template" and no call to run resolves.
///
/// Seen in Vellvm five times, all on `Monads::template stateT<T2, _tcI0::m,
/// std::any, Sum<std::any, std::any>>` in the state-monad interpretation
/// layer.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Monad_option;
struct Nat;
template <typename I>
concept Monad = requires {
  typename I::template m<crane::obj>;
  {
    I::ret(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
  {
    I::bind(std::declval<typename I::template m<crane::obj>>(),
            std::declval<
                crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
};

struct MemberAliasAsTtArg {
  static std::optional<std::pair<Nat, Nat>> use(const Nat &o);
};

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

struct Monad_option {
  template <typename CraneA0> using m = std::optional<CraneA0>;

  static std::optional<crane::obj> ret(crane::obj x) {
    return std::make_optional<crane::obj>(crane::obj(std::move(x)));
  }

  static std::optional<crane::obj>
  bind(std::optional<crane::obj> c1,
       crane::fn<std::optional<crane::obj>(crane::obj)> c2) {
    if (c1.has_value()) {
      const crane::obj &v = *c1;
      return c2(v);
    } else {
      return std::optional<crane::obj>();
    }
  }
};

static_assert(Monad<Monad_option>);
template <typename s, template <typename> class m, typename a>
using stateT = crane::fn<m<std::pair<a, s>>(s)>;

/// @tparam _tcI0 instance of class Monad
template <Monad _tcI0, typename T2>
typename _tcI0::template m<std::pair<Nat, T2>>
run(const std::type_identity_t<stateT<T2, _tcI0::template m, Nat>> &step,
    const T2 &x0_) {
  return crane_container_cast<typename _tcI0::template m<std::pair<Nat, T2>>>(
      step(x0_));
}
