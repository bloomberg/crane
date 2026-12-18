#pragma once
/// @file
/// An `existT` whose family is a type-level function of the key
/// (`entry_semty k`: a predicate and an action over `args k`, as ParseALot's
/// `production_semty`), the action returning `Res nat (value k)` (from qedb,
/// Parser/Symbols.v `sem_res`). The closed `nat` stays concrete and only the
/// key-dependent `value k` is boxed: the action in `e1` is built at
/// `Res<Nat, crane::obj>`, the type the pair stores it at, and `run` matches
/// its result at the type the stored callable returns, opening `v` at `nat`.
/// The argument `(2, 3)` goes into the box at the erased shape
/// `Prod<crane::obj, crane::obj>` and the action reads it back at
/// `Prod<Nat, Nat>`.

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// `bool_` is the datatype of the boolean values `true` and `false`.
enum class Bool_ { TRUE_, FALSE_ };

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

  Bool_ eqb(const Nat &m) const {
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[n_] = *s;
      if (std::holds_alternative<O>(cur_m->v())) {
        return Bool_::FALSE_;
      }
      const auto &[m_] = std::get<S>(cur_m->v());
      cur = n_.get();
      cur_m = m_.get();
    }
    if (std::holds_alternative<O>(cur_m->v())) {
      return Bool_::TRUE_;
    }
    return Bool_::FALSE_;
  }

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

/// `prod A B`, written `A * B`, is the product of `A` and `B`; the pair
/// `pair A B a b` of `a` and `b` is abbreviated `(a,b)`.
template <typename A, typename B> struct Prod {
  // DATA
  A a0;
  B a1;

  // ACCESSORS
  Prod<A, B> clone() const { return {a0, a1}; }

  template <typename U0, typename U1>
    requires crane_convertible<U0, const A &> &&
             crane_convertible<U1, const B &>
  operator Prod<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const B &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static Prod<A, B> pair(A a0, B a1) { return {std::move(a0), std::move(a1)}; }

  A fst() const {
    const auto &[x, _] = *this;
    return x;
  }

  B snd() const {
    const auto &[_, y] = *this;
    return y;
  }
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

struct SigtDependentLambdaBinderType {
  template <typename E, typename A> struct Res {
    // TYPES
    struct ROk {
      A a0;
    };

    struct RErr {
      E a0;
    };

    using variant_t = std::variant<ROk, RErr>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Res() {}

    explicit Res(ROk _v) : v_(std::move(_v)) {}

    explicit Res(RErr _v) : v_(std::move(_v)) {}

    template <typename U0, typename U1>
      requires crane_convertible<E, const U0 &> &&
               crane_convertible<A, const U1 &>
    Res(const Res<U0, U1> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename Res<U0, U1>::ROk>(_other.v())) {
              const auto &[a0] =
                  std::get<typename Res<U0, U1>::ROk>(_other.v());
              return ROk{[&]() -> A {
                if constexpr (crane_convertible<A, const U1 &>) {
                  return crane_convert<A>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[a0] =
                  std::get<typename Res<U0, U1>::RErr>(_other.v());
              return RErr{[&]() -> E {
                if constexpr (crane_convertible<E, const U0 &>) {
                  return crane_convert<E>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            }
          }()) {}

    static Res<E, A> rok(A a0) { return Res<E, A>(ROk{std::move(a0)}); }

    static Res<E, A> rerr(E a0) { return Res<E, A>(RErr{std::move(a0)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename E, typename A, typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const A &> &&
             std::is_invocable_r_v<P, G &, const E &>
  static P Res_rect(F &&rOk, G &&rErr, const Res<E, A> &r) {
    if (std::holds_alternative<typename Res<E, A>::ROk>(r.v())) {
      const auto &[a] = std::get<typename Res<E, A>::ROk>(r.v());
      return rOk(a);
    } else {
      const auto &[e] = std::get<typename Res<E, A>::RErr>(r.v());
      return rErr(e);
    }
  }

  template <typename E, typename A, typename P, typename F, typename G>
  static P Res_rec(F &&rOk, G &&rErr, const Res<E, A> &r) {
    return Res_rect<E, A, P>(rOk, rErr, r);
  }

  enum class Key { KA, KB };

  template <typename P> static P key_rect(P kA, P kB, Key k) {
    switch (k) {
    case Key::KA: {
      return kA;
    }
    case Key::KB: {
      return kB;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P key_rec(P kA, P kB, Key k) {
    return key_rect<P>(std::move(kA), std::move(kB), k);
  }

  using value = crane::obj;
  using args = crane::obj;
  /// A predicate and an action over the key's arguments, as ParseALot's
  /// `production_semty`.
  using entry_semty =
      Prod<crane::fn<Bool_(args)>, crane::fn<Res<Nat, value>(args)>>;
  using entry = SigT<Key, entry_semty>;
  static inline const entry e1 = SigT<Key, entry_semty>::existt(
      Key::KA, Prod<crane::fn<Bool_(crane::obj)>,
                    crane::fn<Res<Nat, crane::obj>(crane::obj)>>::pair(
                   [](crane::obj) { return Bool_::TRUE_; },
                   [](const auto &p) {
                     return Res<Nat, crane::obj>::rok(
                         crane::any_cast<Prod<Nat, Nat>>(
                             crane_any_cast<Prod<Nat, Nat>>(p))
                             .fst().add(crane::any_cast<Prod<Nat, Nat>>(
                                 crane_any_cast<Prod<Nat, Nat>>(p))
                                            .snd()));
                   }));
  static Nat
  run(const SigT<Key, Prod<crane::fn<Bool_(crane::obj)>,
                           crane::fn<Res<Nat, crane::obj>(crane::obj)>>> &e);
  static inline const Bool_ result =
      run(e1).eqb(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))));
};
