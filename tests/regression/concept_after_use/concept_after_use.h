#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

enum class Comparison;
struct Positive;
struct N;

/// Every definitions and early properties about positive numbers
/// are placed in a module `Pos` for qualification purpose.
struct Coq_Pos {
  static Positive succ(const Positive &x);
  static Positive add(const Positive &x, const Positive &y);
  static Positive add_carry(const Positive &x, const Positive &y);
  static Positive mul(const Positive &x, Positive y);
};

enum class Comparison { EQ, LT, GT };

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

/// N is a datatype representing natural numbers in a binary way,
/// by extending the positive datatype with a zero.
/// Numbers in N will also be denoted using a decimal notation;
/// e.g. `6%N` will abbreviate `Npos (xO (xI xH))`
struct N {
  // TYPES
  struct N0 {};

  struct Npos {
    Positive a0;
  };

  using variant_t = std::variant<N0, Npos>;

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

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Pos {
  static Positive pred_double(const Positive &x);

  struct mask {
    // TYPES
    struct IsNul {};

    struct IsPos {
      Positive a0;
    };

    struct IsNeg {};

    using variant_t = std::variant<IsNul, IsPos, IsNeg>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mask() {}

    explicit mask(IsNul _v) : v_(_v) {}

    explicit mask(IsPos _v) : v_(std::move(_v)) {}

    explicit mask(IsNeg _v) : v_(_v) {}

    static mask isnul() { return mask(IsNul{}); }

    static mask ispos(Positive a0) { return mask(IsPos{std::move(a0)}); }

    static mask isneg() { return mask(IsNeg{}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  static mask succ_double_mask(const mask &x);
  static mask double_mask(const mask &x);
  static mask double_pred_mask(const Positive &x);
  static mask sub_mask(const Positive &x, const Positive &y);
  static mask sub_mask_carry(const Positive &x, const Positive &y);
  static Comparison compare_cont(Comparison r, const Positive &x,
                                 const Positive &y);
  static Comparison compare(const Positive &x0_, const Positive &x1_);
  static bool eqb(const Positive &p, const Positive &q);
};

struct BinNat {
  static N succ_double(const N &x);
  static N double_(const N &n);
  /// Subtraction
  static N sub(const N &n, const N &m);
  /// Order
  static Comparison compare(const N &n, const N &m);
  /// Boolean equality and comparison
  static bool leb(const N &x, const N &y);
  /// Euclidean division
  static std::pair<N, N> pos_div_eucl(const Positive &a, const N &b);
  /// Multiplication
  static N mul(const N &n, const N &m);
  /// Boolean equality and comparison
  static bool eqb(const N &n, const N &m);
  /// Euclidean division
  static std::pair<N, N> div_eucl(const N &a, const N &b);
  static N div(const N &a, const N &b);
};

/// A class and a function generic over it, in one module.  Crane emits the
/// class as a C++ concept `Size`, and `walk` as a member template
/// `template <Size _tcI0>` of the module's struct -- but the concept is
/// printed after that struct, so the template names a concept that is not
/// declared yet: "unknown type name 'Size'", and every call to `walk` fails
/// with it.  Moving `Size` into a module of its own, as Vellvm's classes are,
/// orders the output correctly.
///
/// Found while reducing `borrowed_field_moved_into_method`.
struct ConceptAfterUse {
  struct ty {
    // TYPES
    struct TB {
      Positive n;
    };

    struct TA {
      N sz;
      std::shared_ptr<ty> t;
    };

    using variant_t = std::variant<TB, TA>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ty() {}

    explicit ty(TB _v) : v_(std::move(_v)) {}

    explicit ty(TA _v) : v_(std::move(_v)) {}

    static ty tb(Positive n) { return ty(TB{std::move(n)}); }

    static ty ta(N sz, crane::shared_child_slot<ty> t) {
      return ty(TA{std::move(sz), t.take()});
    }

    // MANIPULATORS
    ~ty() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<ty> {
        if (auto *_alt = std::get_if<TA>(&_v)) {
          if (_alt->t && _alt->t.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->t);
          }
        }
        return nullptr;
      };
      std::shared_ptr<ty> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    ty(const ty &) = default;
    ty &operator=(const ty &) = default;
    ty(ty &&) = default;
    ty &operator=(ty &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename F0, typename F1>
    requires std::is_invocable_r_v<T1, F0 &, const Positive &>
  static T1 ty_rect(F0 &&f, F1 &&f0, const ty &t) {
    if (std::holds_alternative<typename ty::TB>(t.v())) {
      const auto &[n0] = std::get<typename ty::TB>(t.v());
      return f(n0);
    } else {
      const auto &[sz1, t1] = std::get<typename ty::TA>(t.v());
      return f0(sz1, *t1, ty_rect<T1>(f, f0, *t1));
    }
  }

  template <typename T1, typename F0, typename F1>
  static T1 ty_rec(F0 &&f, F1 &&f0, const ty &t) {
    return ty_rect<T1>(f, f0, t);
  }

  /// @tparam _tcI0 instance of class Size
  template <typename _tcI0> static N walk(const ty &t) {
    if (std::holds_alternative<typename ty::TB>(t.v())) {
      return N::n0();
    } else {
      const auto &[_, t0] = std::get<typename ty::TA>(t.v());
      return _tcI0::size_of(*t0);
    }
  }

  static N sz(const ty &t);

  struct SizeI {
    static N size_of(ty a0) { return sz(std::move(a0)); }
  };

  static bool check();
};

template <typename I>
concept Size = requires {
  { I::size_of(std::declval<ConceptAfterUse::ty>()) } -> std::convertible_to<N>;
};

static_assert(Size<ConceptAfterUse::SizeI>);
