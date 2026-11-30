#pragma once
/// @file
/// Found by Ephyra round 24, fixed. A `match` on a case expression one of
/// whose branches binds a `let`: the scrutinee is lowered to an immediately
/// invoked lambda (<tt>auto \&\&_sv = [\&]() -\> t3 { \.\.\. }();</tt>), and
/// the
/// typed-fit check under `CRANE_CHECK_IR` put the values that lambda
/// returns in the slot of the enclosing function's result.  The C++ was
/// right; extraction failed.  The lambda's returns now go to its own result
/// (<tt>Match\.iife_return</tt>).
///
/// - `on_t3`: a two-constructor inductive; was "a value of type t3 put in a
/// slot of type nat".
/// - `on_z`: `Z` without a mapping, the shape the generator found (under
/// BDE and std alike).
///
/// Expected: extracts under `CRANE_CHECK_IR`; `on_t3 true 4 = 0`,
/// `on_t3 false 4 = 1`, `on_z true 4 = 0`, `on_z false 4 = 1`.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct Positive;
struct Z;

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {};

struct Pos {
  static Positive succ(const Positive &x);
  static Positive of_succ_nat(uint64_t n);
};

/// positive is a datatype representing the strictly positive integers
/// in a binary way. Starting from 1 (represented by `xH`), one can
/// add a new least significant digit via `xO` (digit 0) or `xI` (digit 1).
/// Numbers in positive will also be denoted using a decimal notation;
/// e.g. `6%positive` will abbreviate `xO (xI xH)`
struct Positive {
  // TYPES
  struct XI {
    std::shared_ptr<Positive> a0;
  };

  struct XO {
    std::shared_ptr<Positive> a0;
  };

  struct XH {};

  using variant_t = std::variant<XI, XO, XH>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Positive() {}

  explicit Positive(XI _v) : v_(std::move(_v)) {}

  explicit Positive(XO _v) : v_(std::move(_v)) {}

  explicit Positive(XH _v) : v_(_v) {}

  static Positive xi(crane::shared_child_slot<Positive> a0) {
    return Positive(XI{a0.take()});
  }

  static Positive xo(crane::shared_child_slot<Positive> a0) {
    return Positive(XO{a0.take()});
  }

  static Positive xh() { return Positive(XH{}); }

  // MANIPULATORS
  ~Positive() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Positive> {
      if (auto *_alt = std::get_if<XI>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<XO>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Positive> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Positive(const Positive &) = default;
  Positive &operator=(const Positive &) = default;
  Positive(Positive &&) = default;
  Positive &operator=(Positive &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// Z is a datatype representing the integers in a binary way.
/// An integer is either zero or a strictly positive number
/// (coded as a positive) or a strictly negative number
/// (whose opposite is stored as a positive value).
/// Numbers in Z will also be denoted using a decimal notation;
/// e.g. `(-6)%Z` will abbreviate `Zneg (xO (xI xH))`
struct Z {
  // TYPES
  struct Z0 {};

  struct Zpos {
    Positive a0;
  };

  struct Zneg {
    Positive a0;
  };

  using variant_t = std::variant<Z0, Zpos, Zneg>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Z() {}

  explicit Z(Z0 _v) : v_(_v) {}

  explicit Z(Zpos _v) : v_(std::move(_v)) {}

  explicit Z(Zneg _v) : v_(std::move(_v)) {}

  static Z z0() { return Z(Z0{}); }

  static Z zpos(Positive a0) { return Z(Zpos{std::move(a0)}); }

  static Z zneg(Positive a0) { return Z(Zneg{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct BinInt {
  /// From `nat` to `Z`
  static Z of_nat(uint64_t n);
};

struct TypedFitScrutineeLet {
  struct t3 {
    // TYPES
    struct A {};

    struct B {
      uint64_t n;
    };

    using variant_t = std::variant<A, B>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    t3() {}

    explicit t3(A _v) : v_(_v) {}

    explicit t3(B _v) : v_(std::move(_v)) {}

    static t3 a() { return t3(A{}); }

    static t3 b(uint64_t n) { return t3(B{n}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename F1>
    requires std::is_invocable_r_v<T1, F1 &, const uint64_t &>
  static T1 t3_rect(T1 f, F1 &&f0, const t3 &t) {
    if (std::holds_alternative<typename t3::A>(t.v())) {
      return f;
    } else {
      const auto &[n0] = std::get<typename t3::B>(t.v());
      return f0(n0);
    }
  }

  template <typename T1, typename F1>
  static T1 t3_rec(T1 f, F1 &&f0, const t3 &t) {
    return t3_rect<T1>(std::move(f), f0, t);
  }

  static uint64_t on_t3(bool b, uint64_t n);
  static uint64_t on_z(bool b, uint64_t n);
};
