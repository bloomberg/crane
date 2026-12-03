#pragma once
/// @file

#include "crane_variant.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstddef>
#include <cstdint>
#include <optional>
#include <type_traits>
#include <utility>

/// `positive` is a datatype representing the strictly positive integers in a
/// binary way. Starting from 1 (represented by `xH`), one can add a new least
/// significant digit via `xO` (digit 0) or `xI` (digit 1). Numbers in
/// `positive` will also be denoted using a decimal notation; e.g. `6%positive`
/// will abbreviate `xO (xI xH)`.
struct Positive {
  // TYPES
  struct XI {
    crane::shared_box<Positive> a0;
  };

  struct XO {
    crane::shared_box<Positive> a0;
  };

  struct XH {};

  using variant_t = crane::shared_variant<XI, XO, XH>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Positive() {}

  explicit Positive(XI _v) : v_(std::move(_v)) {}

  explicit Positive(XO _v) : v_(std::move(_v)) {}

  explicit Positive(XH _v) : v_(_v) {}

  static Positive xi(Positive a0) {
    return Positive(XI{crane::shared_box<Positive>::make(std::move(a0))});
  }

  static Positive xi_crane_reuse(Positive _tok, Positive a0) {
    auto _alt = XI{crane::shared_box<Positive>::make(std::move(a0))};
    if (_tok.v_.try_reuse(std::move(_alt))) {
      return _tok;
    }
    return Positive(XI{std::move(_alt)});
  }

  static Positive xo(Positive a0) {
    return Positive(XO{crane::shared_box<Positive>::make(std::move(a0))});
  }

  static Positive xo_crane_reuse(Positive _tok, Positive a0) {
    auto _alt = XO{crane::shared_box<Positive>::make(std::move(a0))};
    if (_tok.v_.try_reuse(std::move(_alt))) {
      return _tok;
    }
    return Positive(XO{std::move(_alt)});
  }

  static Positive xh() { return Positive(XH{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// `N` is a datatype representing natural numbers in a binary way, by extending
/// the `positive` datatype with a zero. Numbers in `N` will also be denoted
/// using a decimal notation; e.g. `6%N` will abbreviate `Npos (xO (xI xH))`.
struct N {
  // TYPES
  struct N0 {};

  struct Npos {
    Positive a0;
  };

  using variant_t = crane::shared_variant<N0, Npos>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  N() {}

  explicit N(N0 _v) : v_(_v) {}

  explicit N(Npos _v) : v_(std::move(_v)) {}

  static N n0() { return N(N0{}); }

  static N npos(Positive a0) { return N(Npos{std::move(a0)}); }

  static N npos_crane_reuse(N _tok, Positive a0) {
    auto _alt = Npos{std::move(a0)};
    if (_tok.v_.try_reuse(std::move(_alt))) {
      return _tok;
    }
    return N(Npos{std::move(_alt)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// Every definitions and early properties about positive numbers are placed in
/// a module `Pos` for qualification purpose.
struct Coq_Pos {
  static Positive succ(const Positive &x);
  static Positive add(const Positive &x, const Positive &y);
  static Positive add_carry(const Positive &x, const Positive &y);

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A &, A &> &&
             std::is_invocable_r_v<A, F &, A &&, A &&>
  static A iter_op(F &&op, const Positive &p, A a0) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      A a0;
      const Positive *p;
    };

    struct _after_iter_op {
      A a0;
    };

    using _frame = std::variant<_call, _after_iter_op>;
    A _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{std::move(a0), &p});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (crane::holds_alternative<_call>(_popped)) {
        const Positive &p = *crane::get<_call>(_popped).p;
        auto [a0, _] = std::move(crane::get<_call>(_popped));
        _stack.pop_back();
        if (crane::holds_alternative<Positive::XI>(p.v())) {
          const auto &[p0] = crane::get<Positive::XI>(p.v());
          _stack.emplace_back(_after_iter_op{a0});
          _stack.emplace_back(_call{op(a0, a0), p0.get()});
        } else if (crane::holds_alternative<Positive::XO>(p.v())) {
          const auto &[p0] = crane::get<Positive::XO>(p.v());
          _stack.emplace_back(_call{op(a0, a0), p0.get()});
        } else {
          _result = std::move(a0);
        }
      } else {
        auto [a0] = std::move(crane::get<_after_iter_op>(_popped));
        _stack.pop_back();
        _result = op(std::move(a0), std::move(_result));
      }
    }
    return _result;
  }

  static uint64_t to_nat(const Positive &x);
  static Positive of_succ_nat(uint64_t n);
};

struct Pos {
  static Positive succ(const Positive &x);

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A &, A &> &&
             std::is_invocable_r_v<A, F &, A &&, A &&>
  static A iter_op(F &&op, const Positive &p, A a0) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      A a0;
      const Positive *p;
    };

    struct _after_iter_op {
      A a0;
    };

    using _frame = std::variant<_call, _after_iter_op>;
    A _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{std::move(a0), &p});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (crane::holds_alternative<_call>(_popped)) {
        const Positive &p = *crane::get<_call>(_popped).p;
        auto [a0, _] = std::move(crane::get<_call>(_popped));
        _stack.pop_back();
        if (crane::holds_alternative<Positive::XI>(p.v())) {
          const auto &[p0] = crane::get<Positive::XI>(p.v());
          _stack.emplace_back(_after_iter_op{a0});
          _stack.emplace_back(_call{op(a0, a0), p0.get()});
        } else if (crane::holds_alternative<Positive::XO>(p.v())) {
          const auto &[p0] = crane::get<Positive::XO>(p.v());
          _stack.emplace_back(_call{op(a0, a0), p0.get()});
        } else {
          _result = std::move(a0);
        }
      } else {
        auto [a0] = std::move(crane::get<_after_iter_op>(_popped));
        _stack.pop_back();
        _result = op(std::move(a0), std::move(_result));
      }
    }
    return _result;
  }

  static uint64_t to_nat(const Positive &x);
  static Positive of_succ_nat(uint64_t n);
};

struct BinNat {
  static N add(N n, N m);
  /// Translation from `N` to `nat` and back.
  static uint64_t to_nat(const N &a0);
  static N of_nat(uint64_t n);
};

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: a generated program, shrunk by ephyra and reduced by hand.
///
/// Was a wrong value, no diagnostic. With Loopify, Reuse and SharedVariant all
/// on (any two were fine), Stdlib's `Pos.add 9 19` was `20` in C++ instead of
/// `28` (so `N.add 9 19` too, without any N mapping); `Pos.add 1 1`,
/// `Pos.add 3 1`, `Pos.succ 7` were right. No sanitizer report.
///
/// The mutually recursive `Pos.add`/`Pos.add_carry` run as one machine,
/// `add_carry` adopted as an entry taking its arguments by value. Its handler
/// matched them through `v_mut()`, which copies a shared block, and pushed a
/// `_call` of `add` pointing into the copy's fields; the copy died with the
/// handler and the pool gave its memory to the next block.
struct PosAddLoopifyReuseShared {
  static inline const uint64_t a = Coq_Pos::to_nat(Coq_Pos::add(
      Positive::xi(Positive::xo(Positive::xo(Positive::xh()))),
      Positive::xi(Positive::xi(Positive::xo(Positive::xo(Positive::xh()))))));
  static inline const uint64_t b = BinNat::to_nat(BinNat::add(
      N::npos(Positive::xi(Positive::xo(Positive::xo(Positive::xh())))),
      N::npos(Positive::xi(
          Positive::xi(Positive::xo(Positive::xo(Positive::xh())))))));
  static inline const uint64_t c =
      Coq_Pos::to_nat(Coq_Pos::add(Positive::xh(), Positive::xh()));
  static inline const uint64_t d = Coq_Pos::to_nat(Coq_Pos::add_carry(
      Positive::xi(Positive::xo(Positive::xo(Positive::xh()))),
      Positive::xi(Positive::xi(Positive::xo(Positive::xo(Positive::xh()))))));
  static inline const uint64_t e = Coq_Pos::to_nat(Coq_Pos::add(
      Positive::xi(Positive::xi(Positive::xi(Positive::xi(
          Positive::xi(Positive::xi(Positive::xi(Positive::xh()))))))),
      Positive::xh()));
  static inline const uint64_t f =
      Coq_Pos::to_nat(Coq_Pos::add(
          Positive::xi(
              Positive::xi(Positive::xi(Positive::xi(Positive::xi(Positive::xi(
                  Positive::xi(Positive::xi(Positive::xi(Positive::xh()))))))))),
          Positive::xi(
              Positive::xo(
                  Positive::xo(Positive::xo(
                      Positive::xo(Positive::xo(Positive::xo(Positive::xo(
                          Positive::xo(Positive::xo(Positive::xh()))))))))))));
  /// Sums of positives built at run time, so held once, across every carry.
  static uint64_t pos_add(uint64_t x, uint64_t y);
  static uint64_t pos_add_carry(uint64_t x, uint64_t y);
  static uint64_t n_add(uint64_t x, uint64_t y);
};
