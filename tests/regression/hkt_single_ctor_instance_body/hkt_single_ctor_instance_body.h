#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;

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

/// A single-constructor inductive is generated as a plain struct with no
/// `variant_t` and no `v()`.  An instance method whose body pattern-matches on
/// it is still emitted in variant style, against the erased carrier:
///
/// error: use of undeclared identifier 'Mkbox'
/// error: no member named 'v' in 'box\<std::any\>'
template <typename I>
concept Ftor = requires {
  typename I::template F<crane::obj>;
  {
    I::fmap(std::declval<crane::fn<crane::obj(crane::obj)>>(),
            std::declval<typename I::template F<crane::obj>>())
  } -> std::convertible_to<typename I::template F<crane::obj>>;
};
template <typename I>
concept Pointed = requires {
  typename I::template F<crane::obj>;
  {
    I::template pnt<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template F<crane::obj>>;
};

struct HktSingleCtorInstanceBody {
  /// @tparam _tcI0 instance of class Pointed
  /// @tparam _tcI1 instance of class Ftor
  template <Pointed _tcI0, Ftor _tcI1, typename T2>
  static typename _tcI0::template F<T2> pnt(const T2 &x) {
    return _tcI0::template pnt<T2>(x);
  }

  template <typename A> struct box {
    // DATA
    A a0;

    // ACCESSORS
    box<A> clone() const { return {a0}; }

    template <typename CraneU> operator box<CraneU>() const {
      return {[&]() -> CraneU {
        if constexpr (crane_convertible<CraneU, const A &>) {
          return crane_convert<CraneU>(a0);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static box<A> mkbox(A a0) { return {std::move(a0)}; }
  };

  struct FB {
    template <typename CraneA0> using F = box<CraneA0>;

    static box<crane::obj> fmap(crane::fn<crane::obj(crane::obj)> f,
                                box<crane::obj> b) {
      auto &[a0] = b;
      return box<crane::obj>::mkbox(f(std::move(a0)));
    }
  };

  static_assert(Ftor<FB>);

  struct PB {
    template <typename CraneA0> using F = box<CraneA0>;

    template <typename CraneA0> static box<CraneA0> pnt(CraneA0 x) {
      return box<CraneA0>::mkbox(std::move(x));
    }
  };

  static_assert(Pointed<PB>);

  /// @tparam _tcI0 instance of class Pointed
  /// @tparam _tcI1 instance of class Ftor
  template <Pointed _tcI0, Ftor _tcI1>
  static typename _tcI0::template F<Nat> liftme(const Nat &x2_) {
    return pnt<_tcI0, _tcI1, Nat>(x2_);
  }

  static box<Nat> run(const Nat &n);
};
