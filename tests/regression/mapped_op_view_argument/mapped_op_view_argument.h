#pragma once
/// @file
/// Found by Ephyra round 24 (whose generator writes its own typed
/// mappings). Under <tt>Mapping\.Std</tt> a primitive-string parameter that is
/// only read is taken as `std::string_view`.  Passed as an operation
/// mapping's argument typed by a type variable, which the template is
/// given canonically and returns, the view went into the template as it
/// was, so the template's result was a `std::string_view` (or did not
/// type at all) where the declaration returns `std::string`.
///
/// - `deque_fold`: <tt>Mapping\.DequeList</tt>'s `fold_left` with the parameter
/// as
/// the initial accumulator: `auto _a` was a `std::string_view`, which the
/// step `[](std::string a, uint64_t) { return a; }` cannot take.
/// - `maybe_get`: a test-local `OperationMapping` of
/// `mb_get : maybe A -> A -> A` as <tt>_m\.has_value() \? *_m : _d</tt>: the
/// conditional's type was `std::string_view` ("no viable conversion from
/// returned value of type 'std::string_view' to function return type
/// 'std::string'").
///
/// Fixed: the access analysis counted a `Read` argument as one a view may
/// be passed to whatever its binder's type; one the template is given no
/// view of (its binder typed by a type variable) needs the canonical
/// representation, so the parameter is now a `const std::string &`
/// (<tt>Core_plan\.Access\.read_off</tt>).
///
/// Expected: compiles; `result = 6`.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <deque>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>

struct Positive;
struct Z;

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

struct Pos {
  static Positive pred_double(const Positive &x);

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, T1 &, T1 &>
  static T1 iter_op(F0 &&op, const Positive &p, T1 a) {
    if (std::holds_alternative<typename Positive::XI>(p.v())) {
      const auto &[a0] = std::get<typename Positive::XI>(p.v());
      return op(a, iter_op<T1>(op, *a0, op(a, a)));
    } else if (std::holds_alternative<typename Positive::XO>(p.v())) {
      const auto &[a0] = std::get<typename Positive::XO>(p.v());
      return iter_op<T1>(op, *a0, op(a, a));
    } else {
      return a;
    }
  }

  static uint64_t to_nat(const Positive &x);
};

struct IntDef {
  static Z double_(const Z &x);
  static Z succ_double(const Z &x);
};

struct BinInt {
  /// From `Z` to `nat` by rounding negative numbers to 0
  static uint64_t to_nat(const Z &z);
};

struct Uint63Axioms {
  static constexpr uint64_t size = 63;
  /// Translation to Z
  static bool is_zero(int64_t i);
  static bool is_even(int64_t i);
  static Z to_Z_rec(uint64_t n, int64_t i);
  static Z to_Z(int64_t x0_);
};

struct MappedOpViewArgument {
  static std::string deque_fold(const std::deque<uint64_t> &l,
                                const std::string &s);
  static std::string maybe_get(const std::string &s);
  static uint64_t len(std::string_view s);
  static inline const uint64_t result =
      len(std::string_view{deque_fold(
          [](auto _a0, auto _a1) {
            _a1.push_front(_a0);
            return _a1;
          }(UINT64_C(1), [](auto _a0, auto _a1) {
            _a1.push_front(_a0);
            return _a1;
          }(UINT64_C(2), std::deque<uint64_t>{})),
          "xyz")}) +
      len(std::string_view{maybe_get("q")});
};
