#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename A> struct List;
enum class Comparison;
struct Positive;
struct N;
struct Z;

/// Every definitions and early properties about positive numbers
/// are placed in a module `Pos` for qualification purpose.
struct Coq_Pos {
  static Positive succ(const Positive &x);
  static Positive add(const Positive &x, const Positive &y);
  static Positive add_carry(const Positive &x, const Positive &y);
  static Positive mul(const Positive &x, Positive y);
};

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

/// Polymorphic lists and some operations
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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
          }
        }()) {}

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
  static Positive succ(const Positive &x);
  static Positive add(const Positive &x, const Positive &y);
  static Positive add_carry(const Positive &x, const Positive &y);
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
  static Positive mul(const Positive &x, Positive y);
  static Comparison compare_cont(Comparison r, const Positive &x,
                                 const Positive &y);
  static Comparison compare(const Positive &x0_, const Positive &x1_);
  static bool eqb(const Positive &p, const Positive &q);
  static Positive of_succ_nat(const Nat &n);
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
  /// Euclidean division
  static std::pair<N, N> div_eucl(const N &a, const N &b);
  static N div(const N &a, const N &b);
};

struct BinInt {
  static Z double_(const Z &x);
  static Z succ_double(const Z &x);
  static Z pred_double(const Z &x);
  static Z pos_sub(const Positive &x, const Positive &y);
  static Z add(const Z &x, const Z &y);
  static Z mul(const Z &x, const Z &y);
  static bool eqb(const Z &x, const Z &y);
  /// From `nat` to `Z`
  static Z of_nat(const Nat &n);
  /// From `N` to `Z`
  static Z of_N(const N &n);
};

/// `walk` recurses into the element type `ta` of an array type, and adds
/// `size_of ta` into the offset on the way.  `ta` is a field of the borrowed
/// parameter `t` (`const ty &`); `ty`'s recursive field is a `shared_ptr`, so
/// the element node is shared with whoever built `t` -- here the global
/// `arr`.
///
/// The call is emitted as `_tcI0::size_of(std::move( *t0))`: the last read of
/// `ta` is moved into the by-value class method.  That hollows out the element
/// node of `arr` itself, so the second `walk` over `arr` reads a moved-from
/// `positive` (an `XO` whose child is null) and segfaults.
///
/// It takes a class with three methods.  With `Size` cut to one or two
/// methods the same call is emitted as `size_of( *t0)`, no move.  It also
/// takes the <tt>let k := \.\.\.</tt>: without it, no move.
///
/// Found in Vellvm's <tt>Gep\.handle_gep_h</tt> (its `Sizeof` class has three
/// methods): a loop executing one getelementptr twice segfaulted on the
/// second, in <tt>N\.div</tt> under `Sizeof_dtyp`.
///
/// `Size` lives in its own module only because in one module Crane emits the
/// `Size` concept after the struct whose template uses it (a separate,
/// smaller problem).
struct BfmTypes {
  struct ty {
    // TYPES
    struct TB {
      Positive n;
    };

    struct TS {
      bool packed;
      std::shared_ptr<List<ty>> fields;
    };

    struct TA {
      bool vector;
      N sz;
      std::shared_ptr<ty> t;
    };

    using variant_t = std::variant<TB, TS, TA>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ty() {}

    explicit ty(TB _v) : v_(std::move(_v)) {}

    explicit ty(TS _v) : v_(std::move(_v)) {}

    explicit ty(TA _v) : v_(std::move(_v)) {}

    static ty tb(Positive n) { return ty(TB{std::move(n)}); }

    static ty ts(bool packed, List<ty> fields) {
      return ty(TS{packed, std::make_shared<List<ty>>(std::move(fields))});
    }

    static ty ta(bool vector, N sz, crane::shared_child_slot<ty> t) {
      return ty(TA{vector, std::move(sz), t.take()});
    }

    // MANIPULATORS
    ~ty() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<TB>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<TA>(&v_mut())) {
        if (!(_alt->t && _alt->t.use_count() == 1)) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ty>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<TS>(&_v)) {
          if (_alt->fields && _alt->fields.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->fields.get();
            while (std::holds_alternative<typename List<ty>::Cons>(_lp->v())) {
              auto &_lc = std::get<typename List<ty>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<ty>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->fields.reset();
          }
        }
        if (auto *_alt = std::get_if<TA>(&_v)) {
          if (_alt->t && _alt->t.use_count() == 1) {
            _stack.push_back(std::move(_alt->t));
          }
        }
      };
      _drain(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (_cur.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          _drain(_cur->v_mut());
        }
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
};

template <typename I>
concept Size = requires {
  { I::bit_size_of(std::declval<BfmTypes::ty>()) } -> std::convertible_to<N>;
  { I::size_of(std::declval<BfmTypes::ty>()) } -> std::convertible_to<N>;
  { I::align_of(std::declval<BfmTypes::ty>()) } -> std::convertible_to<N>;
};

struct BorrowedFieldMovedIntoMethod {
  /// @tparam _tcI0 instance of class Size
  template <Size _tcI0>
  static std::optional<Z> walk(const BfmTypes::ty &t, const Z &off,
                               const List<Nat> &vs) {
    if (std::holds_alternative<typename List<Nat>::Nil>(vs.v())) {
      return std::make_optional<Z>(off);
    } else {
      const auto &[a0, a1] = std::get<typename List<Nat>::Cons>(vs.v());
      Z k = BinInt::of_nat(a0);
      if (std::holds_alternative<typename BfmTypes::ty::TA>(t.v())) {
        const auto &[_, _, t0] = std::get<typename BfmTypes::ty::TA>(t.v());
        return walk<_tcI0>(
            *t0,
            BinInt::add(off, BinInt::mul(std::move(k),
                                         BinInt::of_N(_tcI0::size_of(*t0)))),
            *a1);
      } else {
        return std::optional<Z>();
      }
    }
  }

  static N sz(const BfmTypes::ty &t);

  struct SizeI {
    static N bit_size_of(BfmTypes::ty t) {
      return BinNat::mul(
          N::npos(Positive::xo(Positive::xo(Positive::xo(Positive::xh())))),
          sz(std::move(t)));
    }

    static N size_of(BfmTypes::ty a0) { return sz(std::move(a0)); }

    static N align_of(BfmTypes::ty a0) { return sz(std::move(a0)); }
  };

  static_assert(Size<SizeI>);
  [[gnu::used]] static inline const BfmTypes::ty arr = BfmTypes::ty::ta(
      false, N::npos(Positive::xo(Positive::xo(Positive::xh()))),
      BfmTypes::ty::tb(Positive::xo(Positive::xo(Positive::xo(
          Positive::xo(Positive::xo(Positive::xo(Positive::xh()))))))));
  static Z get(const std::optional<Z> &o);
  /// Each walk is 3 * 8 = 24.
  static bool check();
};
