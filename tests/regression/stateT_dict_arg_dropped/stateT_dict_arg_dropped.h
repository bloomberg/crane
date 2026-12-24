#pragma once
/// @file
/// A record with a field `S -> m (t * S)`, `m` a type-constructor parameter:
/// ExtLib's `stateT`. The struct declares `m` a plain `typename` given the
/// carrier at the erased element, and the field reads it at its element,
/// `crane::rebind_t<m, std::pair<t, S>>`: a lambda answering
/// `itree E (nat * env)` builds it (`step`), and so do `Monad_stateT`'s `ret`
/// and `bind`, whose carrier passes the inner monad's at `crane::obj`.
/// Expected: `use 1` returns `Ret (1, 2)`.

#include <atomic>
#include <concepts>
#include <crane_itree.h>
#include <memory>
#include <utility>
#include <variant>

template <typename I>
concept Monad = requires {
  typename I::template m<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
  {
    I::template bind<crane::obj, crane::obj>(
        std::declval<typename I::template m<crane::obj>>(),
        std::declval<crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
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

  bool eqb(const Nat &m) const {
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[n_] = *s;
      if (std::holds_alternative<O>(cur_m->v())) {
        return false;
      }
      const auto &[m_] = std::get<S>(cur_m->v());
      cur = n_.get();
      cur_m = m_.get();
    }
    if (std::holds_alternative<O>(cur_m->v())) {
      return true;
    }
    return false;
  }
};

template <typename S, typename m, typename t> struct stateT {
  crane::fn<crane::rebind_t<m, std::pair<t, S>>(S)> runStateT;

  // ACCESSORS
  template <typename U0, typename U1, typename U2>
  operator stateT<U0, U1, U2>() const {
    return {
        crane_convert<crane::fn<crane::rebind_t<U1, std::pair<U2, U0>>(U0)>>(
            runStateT)};
  }
};

/// `Monad_stateT` is not a Global Instance because it can cause an infinite
/// loop in typeclass inference under certain circumstances. Use
/// `Existing Instance Monad_stateT.` to bring the instance into context.
template <Monad MonadI, typename T1> struct Monad_stateT {
  template <typename A0>
  using m = stateT<T1, typename MonadI::template m<crane::obj>, A0>;

  template <typename A0>
  static stateT<T1, typename MonadI::template m<crane::obj>, A0> ret(A0 x) {
    return stateT<T1, typename MonadI::template m<crane::obj>, A0>{
        [=, x = std::move(x)](const T1 &s) {
          return MonadI::template ret<std::pair<A0, T1>>(std::make_pair(x, s));
        }};
  }

  template <typename A0, typename A1>
  static stateT<T1, typename MonadI::template m<crane::obj>, A1> bind(
      stateT<T1, typename MonadI::template m<crane::obj>, A0> c1,
      crane::fn<stateT<T1, typename MonadI::template m<crane::obj>, A1>(A0)> c2) {
    return stateT<T1, typename MonadI::template m<crane::obj>, A1>{[
        =, c1 = std::move(c1), c2 = std::move(c2)](const T1 &s) {
      return MonadI::template bind<std::pair<A0, T1>, std::pair<A1, T1>>(
          crane_container_cast<typename MonadI::template m<std::pair<A0, T1>>>(
              c1.runStateT(s)),
          [=, c2 = c2](const std::pair<A0, T1> &vs) {
            const auto &[v, s0] = vs;
            return crane_container_cast<
                typename MonadI::template m<std::pair<A1, T1>>>(
                c2(v).runStateT(s0));
          });
    }};
  }
};

enum class FailE { THROW };
using env = Nat;
stateT<env, std::shared_ptr<ITree<crane::obj>>, Nat> step(Nat n);
stateT<env, std::shared_ptr<ITree<crane::obj>>, Nat> twice(Nat n);

struct StateTDictArgDropped {
  static std::shared_ptr<ITree<std::pair<Nat, env>>> use(Nat n);
  static bool check(const std::pair<Nat, Nat> &p);
};
