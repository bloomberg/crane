#pragma once
/// @file
/// Found by Ephyra (round 19). A tail-recursive function over a list that
/// passes a primitive string (`Mapping.Std`) to itself rebuilt with
/// `PrimString.sub`, under `Set Crane Loopify`.
///
/// Expected: `result = 34099` (the string loses its first byte twice: 34 bytes,
/// the first is 'c' = 99).
///
/// Fixed: the string parameter is only read, so it is a `std::string_view` (the
/// read view), and Loopify kept it as a `std::string_view` loop variable
/// assigned `crane::string_sub(...)`, a fresh `std::string` temporary: the view
/// dangled once the assignment ended (clang: -Wdangling-assignment-gsl; a frame
/// machine's `_call` field had the same use after free without the warning). A
/// loop variable or frame field of a read view now stays a view only when every
/// recursive call passes it a parameter that outlives the loop; otherwise it
/// holds the canonical `std::string`, copied once out of the caller's view.
/// Typed-mappings regression: main has no read views.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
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
    A a;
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
    return List<A>(Cons{std::move(a), l.take()});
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
  static Positive succ(const Positive &x);
  static Positive pred_double(const Positive &x);

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A &, A &> &&
             std::is_invocable_r_v<A, F &, A &&, A &&>
  static A iter_op(F &&op, const Positive &p, A a) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      A a;
      const Positive *p;
    };

    struct _after_iter_op {
      A a;
    };

    using _frame = std::variant<_call, _after_iter_op>;
    A _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{std::move(a), &p});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const Positive &p = *std::get<_call>(_popped).p;
        auto [a, _] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Positive::XI>(p.v())) {
          const auto &[p0] = std::get<Positive::XI>(p.v());
          _stack.emplace_back(_after_iter_op{a});
          _stack.emplace_back(_call{op(a, a), p0.get()});
        } else if (std::holds_alternative<Positive::XO>(p.v())) {
          const auto &[p0] = std::get<Positive::XO>(p.v());
          _stack.emplace_back(_call{op(a, a), p0.get()});
        } else {
          _result = std::move(a);
        }
      } else {
        auto [a] = std::move(std::get<_after_iter_op>(_popped));
        _stack.pop_back();
        _result = op(std::move(a), std::move(_result));
      }
    }
    return _result;
  }

  static uint64_t to_nat(const Positive &x);
  static Positive of_succ_nat(uint64_t n);
};

struct BinInt {
  /// From `Z` to `nat` by rounding negative numbers to 0.
  static uint64_t to_nat(const Z &z);
  /// From `nat` to `Z`.
  static Z of_nat(uint64_t n);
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
  static int64_t of_pos_rec(uint64_t n, const Positive &p);
  static int64_t of_pos(const Positive &p);
  static int64_t of_Z(const Z &z);
};

struct LoopifyStringViewDangling {
  static uint64_t i2n(int64_t i);
  static int64_t n2i(uint64_t n);
  static uint64_t drop_each(const List<bool> &l, std::string_view s);
  static inline const uint64_t result =
      drop_each(
          List<bool>::cons(true, List<bool>::cons(true, List<bool>::nil())),
          std::string_view{(std::string("abcdefghijklmnopqrstuvwxyz") +
                            std::string("0123456789"))
                               .substr(0, 16777211)});
};
