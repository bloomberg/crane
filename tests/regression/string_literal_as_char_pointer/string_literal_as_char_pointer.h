#pragma once
/// @file
/// Found by Ephyra (round 19). A primitive string literal (Mapping.Std:
/// `std::string`) where C++ deduces the type from the expression.
///
/// Expected: both definitions compile; `nested = 2` (the inner `if` picks
/// `"ab"`) and `mapped = 4` (two copies of `"ab"`).
///
/// Fixed: two compile errors, both because the literal was printed as a bare
/// `"..."`, a `const char*`:
/// - `nested`: the match becomes an immediately invoked lambda without a return
/// type; one arm returned `"x"` (`const char*`) and another
/// `std::string("a") + std::string("b")`: "return type must match previous
/// return type".
/// - `mapped`, under `BoxedFields`: the mapped lambda returned `"ab"`, and
/// `List<std::string>::Cons` needs a `crane::field<std::string>` from it, two
/// user conversions. A literal returned from a lambda without a declared return
/// type, or bound to an `auto` variable, is now constructed as the string
/// (`std::string("x")`). Also on main.

#include "crane_fn.h"
#include "field.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    crane::field<A> a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{crane::field<A>(std::move(a)), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// `positive` is a datatype representing the strictly positive integers in a
/// binary way. Starting from 1 (represented by `xH`), one can add a new least
/// significant digit via `xO` (digit 0) or `xI` (digit 1). Numbers in
/// `positive` will also be denoted using a decimal notation; e.g. `6%positive`
/// will abbreviate `xO (xI xH)`.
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

/// `Z` is a datatype representing the integers in a binary way. An integer is
/// either zero or a strictly positive number (coded as a `positive`) or a
/// strictly negative number (whose opposite is stored as a `positive` value).
/// Numbers in `Z` will also be denoted using a decimal notation; e.g. `(-6)%Z`
/// will abbreviate `Zneg (xO (xI xH))`.
struct Z {
  // TYPES
  struct Z0 {};

  struct Zpos {
    std::shared_ptr<Positive> a0;
  };

  struct Zneg {
    std::shared_ptr<Positive> a0;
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

  static Z zpos(Positive a0) {
    return Z(Zpos{std::make_shared<Positive>(std::move(a0))});
  }

  static Z zneg(Positive a0) {
    return Z(Zneg{std::make_shared<Positive>(std::move(a0))});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Pos {
  static Positive pred_double(const Positive &x);

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A &, A> &&
             std::is_invocable_r_v<A, F &, A &, A &>
  static A iter_op(F &&op, const Positive &p, A a) {
    if (std::holds_alternative<Positive::XI>(p.v())) {
      const auto &[p0] = std::get<Positive::XI>(p.v());
      return op(a, iter_op<A>(op, *p0, op(a, a)));
    } else if (std::holds_alternative<Positive::XO>(p.v())) {
      const auto &[p0] = std::get<Positive::XO>(p.v());
      return iter_op<A>(op, *p0, op(a, a));
    } else {
      return a;
    }
  }

  static uint64_t to_nat(const Positive &x);
};

struct BinInt {
  /// From `Z` to `nat` by rounding negative numbers to 0.
  static uint64_t to_nat(const Z &z);
};

struct IntDef {
  static Z double_(const Z &x);
  static Z succ_double(const Z &x);
};

struct Uint63Axioms {
  static constexpr uint64_t size = 63;
  /// Translation to Z.
  static bool is_zero(int64_t i);
  static bool is_even(int64_t i);
  static Z to_Z_rec(uint64_t n, int64_t i);
  static Z to_Z(int64_t i);
};

struct StringLiteralAsCharPointer {
  static uint64_t len(std::string_view s);
  static inline const uint64_t nested =
      len(std::string_view{[]() -> std::string {
        auto &&_sv = List<uint64_t>::cons(1, List<uint64_t>::nil());
        if (std::holds_alternative<List<uint64_t>::Nil>(_sv.v())) {
          return "x";
        } else {
          if (true || false) {
            return (std::string("a") + std::string("b")).substr(0, 16777211);
          } else {
            return "cde";
          }
        }
      }()});
  static inline const uint64_t mapped =
      0 + len(std::string_view{std::string_view("ab")}) +
      len(std::string_view{std::string_view("ab")});
};
