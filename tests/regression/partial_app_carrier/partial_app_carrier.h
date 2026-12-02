#pragma once
/// @file
/// Crane bug: a monad transformer applied to a partially-applied two-parameter
/// type (`stateT nat (box E)`, Vellvm's `stateT S (itree E)`) does not compile.
///
/// Observed: template \<typename _CraneTcArg\> using
/// _crane_carrier_tc_35ed2f4e6492a577 = box\<_CraneTcArg, std::any\>; struct
/// PartialAppCarrier { template \<typename s, template \<typename\> class m,
/// typename a\> using stateT = std::function\<m\<std::pair\<s, a\>\>(s)\>;
/// template \<typename E, typename A\> struct box { ... }; ... static inline
/// const stateT\<Nat, _crane_carrier_tc_35ed2f4e6492a577, Nat\> get_st = [](Nat
/// s) { return box\<std::any\<std::pair\<Nat, Nat\>\>, std::any\>::box0(...);
/// };
/// - the carrier alias is emitted before, and outside, the struct that declares
/// `box`: error: no template named 'box'
/// - it fills the wrong slot: `box E` partially applied should be
/// `box<E, _CraneTcArg>`, not `box<_CraneTcArg, std::any>`;
/// - `get_st` (polymorphic in `E`) becomes a non-template constant, and its
/// body writes `box<std::any<std::pair<Nat, Nat>>, std::any>`: error: expected
/// '\>' / expected expression
///
/// Reduced from Vellvm's vanilla-ITree extraction: `Semantics/` handlers over
/// `stateT global_env (itree E)` come out as Monads::template
/// stateT\<global_env\<...\>, Itree, T2\> and fail with
/// `too few template arguments for class template 'Itree'` (66x).

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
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

  bool eqb(const Nat &m) const {
    // Tail recursion as a loop.
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[n_] = std::get<Nat::S>(_sv.v());
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return false;
        } else {
          const auto &[m_] = std::get<Nat::S>(cur_m->v());
          cur = n_.get();
          cur_m = m_.get();
        }
      }
    }
  }
};

struct PartialAppCarrier {
  template <typename S, template <typename> class M, typename A>
  using stateT = crane::fn<M<std::pair<S, A>>(S)>;

  template <typename E, typename A> struct box {
    // DATA
    A a;

    // ACCESSORS
    box<E, A> clone() const { return {a}; }

    // CREATORS
    static box<E, A> box0(A a) { return {std::move(a)}; }
  };

  template <typename E, typename A, typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const A &>
  static P box_rect(F0 &&f, const box<E, A> &b) {
    const auto &[a] = b;
    return f(a);
  }

  template <typename E, typename A, typename P, typename F0>
  static P box_rec(F0 &&f, const box<E, A> &b) {
    return box_rect<E, A, P>(f, b);
  }

  struct noE {
    noE() = delete;
  };

  template <typename CraneP0> struct crane_carrier_tch_6096434c9c343c6d {
    template <typename CraneTcArg> using c = box<CraneP0, CraneTcArg>;
  };

  template <typename T1>
  static const stateT<Nat, crane_carrier_tch_6096434c9c343c6d<T1>::template c,
                      Nat> &get_st() {
    static const stateT<Nat, crane_carrier_tch_6096434c9c343c6d<T1>::template c,
                        Nat> v = [](const Nat &s) {
      return box<T1, std::pair<Nat, Nat>>::box0(std::make_pair(s, s));
    };
    return v;
  }

  static inline const box<noE, std::pair<Nat, Nat>> r =
      get_st<noE>()(Nat::s(Nat::s(Nat::s(Nat::o()))));
  static inline const bool is_three = []() {
    const auto &_sv = r;
    const auto &[a0] = _sv;
    const auto &[a, _] = a0;
    return a.eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
  }();
};
