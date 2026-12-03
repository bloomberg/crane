#pragma once
/// @file
/// A record merged into its module's struct, the record of no parameters: the
/// struct is no class template, but a function of the module was spelled as one
/// of a template struct's, `Bag<>::zero`, which does not parse. So was every
/// use of a second inductive's recursor the module declares,
/// `Bag<>::template kind_rect<T1>`.

#include "crane_fn.h"
#include <atomic>
#include <memory>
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

struct RecordModuleFunctionQualifier {
  struct Bag {
    Nat size;
    bool full;
    enum class Kind { SMALL, LARGE };

    template <typename P> static P kind_rect(P small, P large0, Kind k) {
      switch (k) {
      case Kind::SMALL: {
        return small;
      }
      case Kind::LARGE: {
        return large0;
      }
      default:
        std::unreachable();
      }
    }

    template <typename P> static P kind_rec(P small, P large0, Kind k) {
      return kind_rect(std::move(small), std::move(large0), k);
    }

    static inline const Nat zero = Nat::o();

    template <typename A> static A pick(const Bag &b, A x, A y) {
      if (b.full) {
        return x;
      }
      return y;
    }

    static Nat classify(Kind k);
  };

  static inline const Bag empty = Bag{Bag::zero, false};
  static inline const Nat picked =
      Bag::pick(empty, Nat::s(Nat::s(Nat::s(Nat::o()))),
                Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))));
  static inline const Nat large = Bag::classify(Bag::Kind::LARGE);
};
