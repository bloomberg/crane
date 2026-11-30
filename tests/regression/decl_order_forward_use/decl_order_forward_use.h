#pragma once
/// @file
/// A declaration that a pulled-in stdlib function depends on is emitted after
/// the function that mentions it, so the forward declaration does not compile:
///
/// {v
/// no template named 'Prod'
/// v}
///
/// The same ordering pass also emits `Comparison` after `Nat::compare`.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

template <typename A, typename B> struct Prod;

/// `prod A B`, written `A * B`, is the product of `A` and `B`;
/// the pair `pair A B a b` of `a` and `b` is abbreviated `(a,b)`
template <typename A, typename B> struct Prod {
  // DATA
  A a0;
  B a1;

  // ACCESSORS
  Prod<A, B> clone() const { return {a0, a1}; }

  template <typename CraneU0, typename CraneU1>
  operator Prod<CraneU0, CraneU1>() const {
    return {[&]() -> CraneU0 {
              if constexpr (crane_convertible<CraneU0, const A &>) {
                return crane_convert<CraneU0>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> CraneU1 {
              if constexpr (crane_convertible<CraneU1, const B &>) {
                return crane_convert<CraneU1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static Prod<A, B> pair(A a0, B a1) { return {std::move(a0), std::move(a1)}; }

  A fst() const {
    const auto &[a0, _] = *this;
    return a0;
  }
};

struct Nat {
  /// nat is the datatype of natural numbers built from `O` and successor `S`;
  /// note that the constructor name is the letter O.
  /// Numbers in nat can be denoted using a decimal notation;
  /// e.g. `3%nat` abbreviates `S (S (S O))`
  struct nat {
    // TYPES
    struct O {};

    struct S {
      std::shared_ptr<Nat::nat> a0;
    };

    using variant_t = std::variant<O, S>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    nat() {}

    explicit nat(O _v) : v_(_v) {}

    explicit nat(S _v) : v_(std::move(_v)) {}

    static Nat::nat o() { return Nat::nat(O{}); }

    static Nat::nat s(crane::shared_child_slot<Nat::nat> a0) {
      return Nat::nat(S{a0.take()});
    }

    // MANIPULATORS
    ~nat() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat::nat> {
        if (auto *_alt = std::get_if<S>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<Nat::nat> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    nat(const nat &) = default;
    nat &operator=(const nat &) = default;
    nat(nat &&) = default;
    nat &operator=(nat &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    Nat::nat div(const Nat::nat &y) const {
      if (std::holds_alternative<typename Nat::nat::O>(y.v())) {
        return y;
      } else {
        const auto &[a0] = std::get<typename Nat::nat::S>(y.v());
        return Nat::divmod(*this, *a0, Nat::nat::o(), *a0).fst();
      }
    }
  };

  /// This division is linear and tail-recursive.
  /// In divmod, @p y is the predecessor of the actual divisor,
  /// and @p u is @p y minus the real remainder
  static Prod<Nat::nat, Nat::nat> divmod(const Nat::nat &x, const Nat::nat &y,
                                         const Nat::nat &q, const Nat::nat &u);
};

struct DeclOrderForwardUse {
  static Nat::nat d(const Nat::nat &x0_, const Nat::nat &x1_);
  static inline const Nat::nat test =
      d(Nat::nat::s(Nat::nat::s(Nat::nat::s(
          Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::s(Nat::nat::o()))))))),
        Nat::nat::s(Nat::nat::s(Nat::nat::o())));
};
