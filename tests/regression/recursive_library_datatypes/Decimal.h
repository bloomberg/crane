#pragma once
/// @file
/// ## Decimal numbers

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

namespace Decimal {
struct Uint;

struct Little {
  /// Successor of little-endian numbers.
  static Uint succ(const Uint &d);
  /// Doubling little-endian numbers.
  static Uint double_(const Uint &d);
  static Uint succ_double(const Uint &d);
};

/// Unsigned integers are just lists of digits. For instance, ten is (D1 (D0
/// Nil)).
struct Uint {
  // TYPES
  struct Nil {};

  struct D0 {
    std::shared_ptr<Uint> a0;
  };

  struct D1 {
    std::shared_ptr<Uint> a0;
  };

  struct D2 {
    std::shared_ptr<Uint> a0;
  };

  struct D3 {
    std::shared_ptr<Uint> a0;
  };

  struct D4 {
    std::shared_ptr<Uint> a0;
  };

  struct D5 {
    std::shared_ptr<Uint> a0;
  };

  struct D6 {
    std::shared_ptr<Uint> a0;
  };

  struct D7 {
    std::shared_ptr<Uint> a0;
  };

  struct D8 {
    std::shared_ptr<Uint> a0;
  };

  struct D9 {
    std::shared_ptr<Uint> a0;
  };

  using variant_t = std::variant<Nil, D0, D1, D2, D3, D4, D5, D6, D7, D8, D9>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Uint() {}

  explicit Uint(Nil _v) : v_(_v) {}

  explicit Uint(D0 _v) : v_(std::move(_v)) {}

  explicit Uint(D1 _v) : v_(std::move(_v)) {}

  explicit Uint(D2 _v) : v_(std::move(_v)) {}

  explicit Uint(D3 _v) : v_(std::move(_v)) {}

  explicit Uint(D4 _v) : v_(std::move(_v)) {}

  explicit Uint(D5 _v) : v_(std::move(_v)) {}

  explicit Uint(D6 _v) : v_(std::move(_v)) {}

  explicit Uint(D7 _v) : v_(std::move(_v)) {}

  explicit Uint(D8 _v) : v_(std::move(_v)) {}

  explicit Uint(D9 _v) : v_(std::move(_v)) {}

  static Uint nil() { return Uint(Nil{}); }

  static Uint d0(crane::shared_child_slot<Uint> a0) {
    return Uint(D0{a0.take()});
  }

  static Uint d1(crane::shared_child_slot<Uint> a0) {
    return Uint(D1{a0.take()});
  }

  static Uint d2(crane::shared_child_slot<Uint> a0) {
    return Uint(D2{a0.take()});
  }

  static Uint d3(crane::shared_child_slot<Uint> a0) {
    return Uint(D3{a0.take()});
  }

  static Uint d4(crane::shared_child_slot<Uint> a0) {
    return Uint(D4{a0.take()});
  }

  static Uint d5(crane::shared_child_slot<Uint> a0) {
    return Uint(D5{a0.take()});
  }

  static Uint d6(crane::shared_child_slot<Uint> a0) {
    return Uint(D6{a0.take()});
  }

  static Uint d7(crane::shared_child_slot<Uint> a0) {
    return Uint(D7{a0.take()});
  }

  static Uint d8(crane::shared_child_slot<Uint> a0) {
    return Uint(D8{a0.take()});
  }

  static Uint d9(crane::shared_child_slot<Uint> a0) {
    return Uint(D9{a0.take()});
  }

  // MANIPULATORS
  ~Uint();
  Uint(const Uint &) = default;
  Uint &operator=(const Uint &) = default;
  Uint(Uint &&) = default;
  Uint &operator=(Uint &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename P, typename F, typename G, typename H, typename I,
            typename J, typename K, typename L, typename M, typename N,
            typename O>
  P uint_rect(P nil, F &&d0, G &&d1, H &&d2, I &&d3, J &&d4, K &&d5, L &&d6,
              M &&d7, N &&d8, O &&d9) const {
    const Uint *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const Uint *_self;
    };

    struct _after_uint_rect {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D1 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D2 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D3 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D4 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D5 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D6 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D7 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D8 {
      std::shared_ptr<Uint> u0;
    };

    struct _after_uint_rect_in_D9 {
      std::shared_ptr<Uint> u0;
    };

    using _frame = std::variant<_call, _after_uint_rect, _after_uint_rect_in_D1,
                                _after_uint_rect_in_D2, _after_uint_rect_in_D3,
                                _after_uint_rect_in_D4, _after_uint_rect_in_D5,
                                _after_uint_rect_in_D6, _after_uint_rect_in_D7,
                                _after_uint_rect_in_D8, _after_uint_rect_in_D9>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = nil;
        } else if (std::holds_alternative<D0>(_self->v())) {
          const auto &[u0] = std::get<D0>(_self->v());
          _stack.emplace_back(_after_uint_rect{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<D1>(_self->v())) {
          const auto &[u0] = std::get<D1>(_self->v());
          _stack.emplace_back(_after_uint_rect_in_D1{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<D2>(_self->v())) {
          const auto &[u0] = std::get<D2>(_self->v());
          _stack.emplace_back(_after_uint_rect_in_D2{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<D3>(_self->v())) {
          const auto &[u0] = std::get<D3>(_self->v());
          _stack.emplace_back(_after_uint_rect_in_D3{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<D4>(_self->v())) {
          const auto &[u0] = std::get<D4>(_self->v());
          _stack.emplace_back(_after_uint_rect_in_D4{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<D5>(_self->v())) {
          const auto &[u0] = std::get<D5>(_self->v());
          _stack.emplace_back(_after_uint_rect_in_D5{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<D6>(_self->v())) {
          const auto &[u0] = std::get<D6>(_self->v());
          _stack.emplace_back(_after_uint_rect_in_D6{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<D7>(_self->v())) {
          const auto &[u0] = std::get<D7>(_self->v());
          _stack.emplace_back(_after_uint_rect_in_D7{u0});
          _stack.emplace_back(_call{u0.get()});
        } else if (std::holds_alternative<D8>(_self->v())) {
          const auto &[u0] = std::get<D8>(_self->v());
          _stack.emplace_back(_after_uint_rect_in_D8{u0});
          _stack.emplace_back(_call{u0.get()});
        } else {
          const auto &[u0] = std::get<D9>(_self->v());
          _stack.emplace_back(_after_uint_rect_in_D9{u0});
          _stack.emplace_back(_call{u0.get()});
        }
      } else if (std::holds_alternative<_after_uint_rect>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect>(_popped));
        _stack.pop_back();
        _result = d0(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D1>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D1>(_popped));
        _stack.pop_back();
        _result = d1(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D2>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D2>(_popped));
        _stack.pop_back();
        _result = d2(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D3>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D3>(_popped));
        _stack.pop_back();
        _result = d3(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D4>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D4>(_popped));
        _stack.pop_back();
        _result = d4(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D5>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D5>(_popped));
        _stack.pop_back();
        _result = d5(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D6>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D6>(_popped));
        _stack.pop_back();
        _result = d6(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D7>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D7>(_popped));
        _stack.pop_back();
        _result = d7(*u0, std::move(_result));
      } else if (std::holds_alternative<_after_uint_rect_in_D8>(_popped)) {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D8>(_popped));
        _stack.pop_back();
        _result = d8(*u0, std::move(_result));
      } else {
        auto [u0] = std::move(std::get<_after_uint_rect_in_D9>(_popped));
        _stack.pop_back();
        _result = d9(*u0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G, typename H, typename I,
            typename J, typename K, typename L, typename M, typename N,
            typename O>
  P uint_rec(P nil, F &&d0, G &&d1, H &&d2, I &&d3, J &&d4, K &&d5, L &&d6,
             M &&d7, N &&d8, O &&d9) const {
    return this->template uint_rect<P>(std::move(nil), d0, d1, d2, d3, d4, d5,
                                       d6, d7, d8, d9);
  }

  bool uint_beq(const Uint &y) const;
  bool uint_eq_dec(const Uint &y) const;
  uint64_t nb_digits() const;
  /// `nzhead` removes all head zero digits.
  Uint nzhead() const;
  /// `unorm` : normalization of unsigned integers.
  Uint unorm() const;
  /// For conversions with binary numbers, it is easier to operate on
  /// little-endian numbers.
  Uint revapp(Uint d_) const;

  Uint rev() const { return this->revapp(Uint::nil()); }

  Uint app(Uint d_) const { return this->rev().revapp(std::move(d_)); }

  /// `nztail` removes all trailing zero digits and return both the result and
  /// the number of removed digits.
  std::pair<Uint, uint64_t> nztail() const;
  /// `del_head n d` removes @p n digits at beginning of `d` or returns `zero`
  /// if `d` has less than @p n digits.
  Uint del_head(uint64_t n) const;

  /// `del_tail n d` removes @p n digits at end of `d` or returns `zero` if `d`
  /// has less than @p n digits.
  Uint del_tail(uint64_t n) const { return this->rev().del_head(n).rev(); }

  /// Pseudo-conversion functions used when declaring Number Notations on `uint`
  /// and `int`.
  Uint uint_of_uint() const { return *this; }
};

/// For signed integers, we use two constructors `Pos` and `Neg`.
struct Signed_int {
  // TYPES
  struct Pos {
    Uint d;
  };

  struct Neg {
    Uint d;
  };

  using variant_t = std::variant<Pos, Neg>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Signed_int() {}

  explicit Signed_int(Pos _v) : v_(std::move(_v)) {}

  explicit Signed_int(Neg _v) : v_(std::move(_v)) {}

  static Signed_int pos(Uint d) { return Signed_int(Pos{std::move(d)}); }

  static Signed_int neg(Uint d) { return Signed_int(Neg{std::move(d)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  bool signed_int_beq(const Signed_int &y) const;
  bool signed_int_eq_dec(const Signed_int &y) const;
  /// `norm` : normalization of signed integers.
  Signed_int norm() const;
  /// A few easy operations. For more advanced computations, use the conversions
  /// with other Rocq numeral datatypes (e.g. Z) and the operations on them.
  Signed_int opp() const;
  Uint abs() const;
  Signed_int app_int(Uint d2) const;
  std::pair<Signed_int, uint64_t> nztail_int() const;
  Uint del_head_int(uint64_t n) const;
  Signed_int del_tail_int(uint64_t n) const;

  Signed_int int_of_int() const { return *this; }
};

/// For decimal numbers, we use two constructors `Decimal` and `DecimalExp`,
/// depending on whether or not they are given with an exponent (e.g.,
/// 1.02e+01). `i` is the integral part while `f` is the fractional part (beware
/// that leading zeroes do matter).
struct Decimal {
  // TYPES
  struct Decimal0 {
    Signed_int i;
    Uint f;
  };

  struct DecimalExp {
    Signed_int i;
    Uint f;
    Signed_int e;
  };

  using variant_t = std::variant<Decimal0, DecimalExp>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Decimal() {}

  explicit Decimal(Decimal0 _v) : v_(std::move(_v)) {}

  explicit Decimal(DecimalExp _v) : v_(std::move(_v)) {}

  static Decimal decimal0(Signed_int i, Uint f) {
    return Decimal(Decimal0{std::move(i), std::move(f)});
  }

  static Decimal decimalexp(Signed_int i, Uint f, Signed_int e) {
    return Decimal(DecimalExp{std::move(i), std::move(f), std::move(e)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  bool decimal_beq(const Decimal &y) const;
  bool decimal_eq_dec(const Decimal &y) const;
};
} // namespace Decimal
