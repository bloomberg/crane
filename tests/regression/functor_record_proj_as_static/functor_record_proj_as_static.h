#pragma once
/// @file
/// A record field of a module obtained by *functor application*, projected from
/// outside that module's struct.
///
/// `IM.this m` is `m.this_`. It used to come out as a module-scoped static call
/// instead,
///
/// return raw_size\<T1\>(IM::template this_\<T1\>(m));
///
/// giving `error: no member named 'this_' in 'Make<Z_as_OT>'` -- a call to
/// something that was never going to exist, since a projection that is never
/// used higher-order is not emitted as a function at all. The rewrite that
/// turns a projection into a member access was guarded on the projection having
/// no type arguments, and this one is applied at `A`. A record in an ordinary
/// <tt>Module \.\.\. End</tt> did not reproduce it: there the projection is
/// monomorphic by the time it is called.
///
/// The field is named `this`, so the test also pins that the member access is
/// spelled with the escaped field name `this_` rather than the raw Rocq label.
///
/// Only one of the two printer sites is covered here. The fix relaxed the same
/// guard at both the call site and the higher-order site -- the one that prints
/// a projection used as a function value as
/// `[](const auto &_x) { return _x.field; }` -- and nothing in this suite, or
/// in Vellvm, uses a projection higher-order with type arguments or with a
/// keyword field name. That half is carried by the argument that two sites
/// answering one question should not disagree, and by nothing measured.
///
/// Seen in Vellvm at `vellvm_bench.h:8808`, from
/// `src/rocq/Utils/IntMaps.v:193`:
///
/// Definition IM_greatest_key {A} (m : IM.t A) : option Z :=
/// IM_raw_greatest_key (IM.this m).
///
/// with `IM` declared at `IntMaps.v:32` as
/// `Module IM := FMapAVL.Make(Stdlib.Structures.OrderedTypeEx.Z_as_OT).`

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

enum class Comparison;

struct Datatypes {
  static Comparison CompOpp(Comparison r);
};

struct Positive;

struct Pos {
  static Positive succ(const Positive &x);
  static Positive add(const Positive &x, const Positive &y);
  static Positive add_carry(const Positive &x, const Positive &y);
  static Positive pred_double(const Positive &x);
  static Positive mul(const Positive &x, Positive y);
  static Comparison compare_cont(Comparison r, const Positive &x,
                                 const Positive &y);
  static Comparison compare(const Positive &x, const Positive &y);
  static bool eqb(const Positive &p, const Positive &q);
};

/// Every definitions and early properties about positive numbers are placed in
/// a module `Pos` for qualification purpose.
struct Coq_Pos {
  static bool eq_dec(const Positive &p, const Positive &x0);
};

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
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

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[p] = std::get<Nat::S>(_sv.v());
        auto _cell = Nat::S(nullptr);
        Nat &_node =
            _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Nat::S>(_node.v_mut()).a0;
        cur = p.get();
        continue;
      }
    }
    return std::move(*_root);
  }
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, A &, T1 &&>
  T1 fold_right(F0 &&f, T1 a0) const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of fold_right.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right {
      A b;
    };

    using _frame = std::variant<_call, _after_fold_right>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = std::move(std::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, std::move(_result));
      }
    }
    return _result;
  }

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = l1.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

enum class Comparison { EQ, LT, GT };

/// positive is a datatype representing the strictly positive integers in a
/// binary way. Starting from 1 (represented by `xH`), one can add a new least
/// significant digit via `xO` (digit 0) or `xI` (digit 1). Numbers in positive
/// will also be denoted using a decimal notation; e.g. `6%positive` will
/// abbreviate `xO (xI xH)`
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

/// Z is a datatype representing the integers in a binary way. An integer is
/// either zero or a strictly positive number (coded as a positive) or a
/// strictly negative number (whose opposite is stored as a positive value).
/// Numbers in Z will also be denoted using a decimal notation; e.g. `(-6)%Z`
/// will abbreviate `Zneg (xO (xI xH))`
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

template <typename X> struct Compare;
template <typename M>
concept EqLtLe = requires {
  typename M::t;
};

template <EqLtLe O, typename P> struct MakeOrderTac {};

struct BinInt {
  static Z double_(const Z &x);
  static Z succ_double(const Z &x);
  static Z pred_double(const Z &x);
  static Z pos_sub(const Positive &x, const Positive &y);
  static Z add(const Z &x, const Z &y);
  static Z opp(const Z &x);
  static Z sub(const Z &m, const Z &n);
  static Z mul(const Z &x, const Z &y);
  static Comparison compare(const Z &x, const Z &y);
  /// Boolean equality and comparisons
  static bool leb(const Z &x, const Z &y);
  static bool ltb(const Z &x, const Z &y);
  static bool eqb(const Z &x, const Z &y);
  static Z max(Z n, Z m);
  static bool eq_dec(const Z &x, const Z &y);
};

template <typename X> struct Compare {
  // TYPES
  struct LT {};

  struct EQ {};

  struct GT {};

  using variant_t = std::variant<LT, EQ, GT>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Compare() {}

  explicit Compare(LT _v) : v_(_v) {}

  explicit Compare(EQ _v) : v_(_v) {}

  explicit Compare(GT _v) : v_(_v) {}

  static Compare<X> lt() { return Compare<X>(LT{}); }

  static Compare<X> eq() { return Compare<X>(EQ{}); }

  static Compare<X> gt() { return Compare<X>(GT{}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

template <typename M>
concept OrderedType = requires {
  typename M::t;
  {
    M::compare(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<Compare<typename M::t>>;
  {
    M::eq_dec(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
};

/// Additional properties that can be derived from signature `OrderedType`.
template <OrderedType O> struct OrderedTypeFacts {
  struct TO {
    using t = typename O::t;
  };

  struct IsTO {};

  using OrderTac = MakeOrderTac<TO, IsTO>;

  /// For compatibility reasons
  static bool eq_dec(typename O::t x, typename O::t x0) {
    return O::eq_dec(std::move(x), std::move(x0));
  }

  static bool lt_dec(typename O::t x, typename O::t y) {
    auto &&_sv = O::compare(std::move(x), std::move(y));
    if (std::holds_alternative<typename Compare<typename O::t>::LT>(_sv.v())) {
      return true;
    } else {
      return false;
    }
  }

  static bool eqb(typename O::t x, typename O::t y) {
    if (eq_dec(std::move(x), std::move(y))) {
      return true;
    }
    return false;
  }
};

template <OrderedType O> struct KeyOrderedType {
  using MO = OrderedTypeFacts<O>;
};

template <typename M>
concept Int = requires {
  typename M::t;
  { M::i2z(std::declval<typename M::t>()) } -> std::same_as<Z>;
  requires (requires {
    {
      M::_0
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::_0()
    }
    -> std::convertible_to<typename M::t>;
  });
  requires (requires {
    {
      M::_1
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::_1()
    }
    -> std::convertible_to<typename M::t>;
  });
  requires (requires {
    {
      M::_2
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::_2()
    }
    -> std::convertible_to<typename M::t>;
  });
  requires (requires {
    {
      M::_3
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::_3()
    }
    -> std::convertible_to<typename M::t>;
  });
  {
    M::add(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<typename M::t>;
  { M::opp(std::declval<typename M::t>()) } -> std::same_as<typename M::t>;
  {
    M::sub(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<typename M::t>;
  {
    M::mul(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<typename M::t>;
  {
    M::max(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<typename M::t>;
  {
    M::eqb(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
  {
    M::ltb(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
  {
    M::leb(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
  {
    M::gt_le_dec(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
  {
    M::ge_lt_dec(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
  {
    M::eq_dec(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
};

/// It's always nice to know that our `Int` interface is realizable :-)
struct Z_as_Int {
  using t = Z;
  static inline const Z _0 = Z::z0();
  static inline const Z _1 = Z::zpos(Positive::xh());
  static inline const Z _2 = Z::zpos(Positive::xo(Positive::xh()));
  static inline const Z _3 = Z::zpos(Positive::xi(Positive::xh()));
  static Z add(const Z &x, const Z &y);
  static Z opp(const Z &x);
  static Z sub(const Z &m, const Z &n);
  static Z mul(const Z &x, const Z &y);
  static Z max(Z n, Z m);
  static bool eqb(const Z &x, const Z &y);
  static bool ltb(const Z &x, const Z &y);
  static bool leb(const Z &x, const Z &y);
  static bool eq_dec(const Z &x, const Z &y);
  static bool gt_le_dec(const Z &i, const Z &j);
  static bool ge_lt_dec(const Z &i, const Z &j);
  static Z i2z(Z n);
};

template <OrderedType X> struct Coq_Raw {
  using MX = OrderedTypeFacts<X>;
  using PX = KeyOrderedType<X>;
  using key = typename X::t;
  template <typename Elt> using t = List<std::pair<typename X::t, Elt>>;

  template <typename T1> static const t<T1> &empty() {
    static const t<T1> v = List<std::pair<typename X::t, T1>>::nil();
    return v;
  }

  template <typename T1>
  static bool is_empty(const List<std::pair<typename X::t, T1>> &l) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(l.v())) {
      return true;
    } else {
      return false;
    }
  }

  template <typename T1>
  static bool mem(typename X::t k,
                  const List<std::pair<typename X::t, T1>> &s) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(s.v())) {
      return false;
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(s.v());
      const auto &[k_, _] = p;
      auto &&_sv = X::compare(k, k_);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return false;
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return true;
      } else {
        return mem<T1>(std::move(k), *l);
      }
    }
  }

  template <typename T1>
  static std::optional<T1> find(typename X::t k,
                                const List<std::pair<typename X::t, T1>> &s) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(s.v())) {
      return std::optional<T1>();
    } else {
      const auto &[p, s_] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(s.v());
      const auto &[k_, x] = p;
      auto &&_sv = X::compare(k, k_);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return std::optional<T1>();
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return std::make_optional<T1>(x);
      } else {
        return find<T1>(std::move(k), *s_);
      }
    }
  }

  template <typename T1>
  static t<T1> add(typename X::t k, const T1 &x,
                   const List<std::pair<typename X::t, T1>> &s) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(s.v())) {
      return List<std::pair<typename X::t, T1>>::cons(
          std::make_pair(std::move(k), x),
          List<std::pair<typename X::t, T1>>::nil());
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(s.v());
      const auto &[k_, y] = p;
      auto &&_sv = X::compare(k, k_);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return List<std::pair<typename X::t, T1>>::cons(
            std::make_pair(std::move(k), x), s);
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return List<std::pair<typename X::t, T1>>::cons(
            std::make_pair(std::move(k), x), crane::shared_child(l));
      } else {
        return List<std::pair<typename X::t, T1>>::cons(
            std::make_pair(k_, y), add<T1>(std::move(k), x, *l));
      }
    }
  }

  template <typename T1>
  static t<T1> remove(typename X::t k,
                      const List<std::pair<typename X::t, T1>> &s) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(s.v())) {
      return List<std::pair<typename X::t, T1>>::nil();
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(s.v());
      const auto &[k_, x] = p;
      auto &&_sv = X::compare(k, k_);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return s;
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return *l;
      } else {
        return List<std::pair<typename X::t, T1>>::cons(
            std::make_pair(k_, x), remove<T1>(std::move(k), *l));
      }
    }
  }

  template <typename T1>
  static t<T1> elements(List<std::pair<typename X::t, T1>> m) {
    return m;
  }

  template <typename T1, typename T2, typename F0>
  static T2 fold(F0 &&f, const List<std::pair<typename X::t, T1>> &m, T2 acc) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m.v())) {
      return acc;
    } else {
      const auto &[p, m_] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m.v());
      const auto &[k, e] = p;
      return fold<T1, T2>(f, *m_, f(k, e, std::move(acc)));
    }
  }

  template <typename T1, typename F0>
  static bool equal(F0 &&cmp, const List<std::pair<typename X::t, T1>> &m,
                    const List<std::pair<typename X::t, T1>> &m_) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m.v())) {
      if (std::holds_alternative<
              typename List<std::pair<typename X::t, T1>>::Nil>(m_.v())) {
        return true;
      } else {
        return false;
      }
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m.v());
      const auto &[x, e] = p;
      if (std::holds_alternative<
              typename List<std::pair<typename X::t, T1>>::Nil>(m_.v())) {
        return false;
      } else {
        const auto &[p0, l_] =
            std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m_.v());
        const auto &[x_, e_] = p0;
        auto &&_sv = X::compare(x, x_);
        if (std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
          return cmp(e, e_) && equal<T1>(cmp, *l, *l_);
        } else {
          return false;
        }
      }
    }
  }

  template <typename T1, typename T2, typename F0>
  static t<T2> map(F0 &&f, const List<std::pair<typename X::t, T1>> &m) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m.v())) {
      return List<std::pair<typename X::t, T2>>::nil();
    } else {
      const auto &[p, m_] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m.v());
      const auto &[k, e] = p;
      return List<std::pair<typename X::t, T2>>::cons(std::make_pair(k, f(e)),
                                                      map<T1, T2>(f, *m_));
    }
  }

  template <typename T1, typename T2, typename F0>
  static t<T2> mapi(F0 &&f, const List<std::pair<typename X::t, T1>> &m) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m.v())) {
      return List<std::pair<typename X::t, T2>>::nil();
    } else {
      const auto &[p, m_] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m.v());
      const auto &[k, e] = p;
      return List<std::pair<typename X::t, T2>>::cons(
          std::make_pair(k, f(k, e)), mapi<T1, T2>(f, *m_));
    }
  }

  template <typename T1>
  static List<std::pair<key, T1>>
  option_cons(typename X::t k, const std::optional<T1> &o,
              List<std::pair<typename X::t, T1>> l) {
    if (o.has_value()) {
      const T1 &e = *o;
      return List<std::pair<typename X::t, T1>>::cons(
          std::make_pair(std::move(k), e), std::move(l));
    }
    return l;
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static t<T3> map2_l(F0 &&f, const List<std::pair<typename X::t, T1>> &m) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m.v())) {
      return List<std::pair<typename X::t, T3>>::nil();
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m.v());
      const auto &[k, e] = p;
      return option_cons<T3>(k,
                             f(std::make_optional<T1>(e), std::optional<T2>()),
                             map2_l<T1, T2, T3>(f, *l));
    }
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static t<T3> map2_r(F0 &&f, const List<std::pair<typename X::t, T2>> &m_) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T2>>::Nil>(m_.v())) {
      return List<std::pair<typename X::t, T3>>::nil();
    } else {
      const auto &[p, l_] =
          std::get<typename List<std::pair<typename X::t, T2>>::Cons>(m_.v());
      const auto &[k, e_] = p;
      return option_cons<T3>(k,
                             f(std::optional<T1>(), std::make_optional<T2>(e_)),
                             map2_r<T1, T2, T3>(f, *l_));
    }
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static t<T3> map2(F0 &&f, List<std::pair<typename X::t, T1>> m,
                    const t<T2> &x) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m.v())) {
      return map2_r<T1, T2, T3>(f, x);
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m.v());
      const auto &[k, e] = p;
      auto map2_aux_impl = [&](auto &_self_map2_aux,
                               const List<std::pair<typename X::t,
                                                    T2>> &m_)
          -> List<std::pair<typename X::t, T3>> {
        if (std::holds_alternative<
                typename List<std::pair<typename X::t, T2>>::Nil>(m_.v())) {
          return map2_l<T1, T2, T3>(f, m);
        } else {
          const auto &[p0, l_] =
              std::get<typename List<std::pair<typename X::t, T2>>::Cons>(
                  m_.v());
          const auto &[k_, e_] = p0;
          auto &&_sv = X::compare(k, k_);
          if (std::holds_alternative<typename Compare<typename X::t>::LT>(
                  _sv.v())) {
            return option_cons<T3>(
                k, f(std::make_optional<T1>(e), std::optional<T2>()),
                map2<T1, T2, T3>(f, *l, m_));
          } else if (
              std::holds_alternative<typename Compare<typename X::t>::EQ>(
                  _sv.v())) {
            return option_cons<T3>(
                k, f(std::make_optional<T1>(e), std::make_optional<T2>(e_)),
                map2<T1, T2, T3>(f, *l, *l_));
          } else {
            return option_cons<T3>(
                k_, f(std::optional<T1>(), std::make_optional<T2>(e_)),
                _self_map2_aux(_self_map2_aux, *l_));
          }
        }
      };
      auto map2_aux = [&](const List<std::pair<typename X::t,
                                               T2>> &m_)
          -> List<std::pair<typename X::t, T3>> {
        return map2_aux_impl(map2_aux_impl, m_);
      };
      return map2_aux(x);
    }
  }

  template <typename T1, typename T2>
  static t<std::pair<std::optional<T1>, std::optional<T2>>>
  combine(List<std::pair<typename X::t, T1>> m, const t<T2> &x) {
    if (std::holds_alternative<typename List<std::pair<typename X::t,
                                                       T1>>::Nil>(m.v())) {
      return map<T2, std::pair<std::optional<T1>, std::optional<T2>>>(
          [](const T2 &e_) {
            return std::make_pair(std::optional<T1>(),
                                  std::make_optional<T2>(e_));
          },
          x);
    } else {
      const auto &[p, l] =
          std::get<typename List<std::pair<typename X::t, T1>>::Cons>(m.v());
      const List<std::pair<typename X::t, T1>> &l_value = *l;
      const auto &[k, e] = p;
      auto combine_aux_impl = [&](auto &_self_combine_aux,
                                  const List<std::pair<typename X::t,
                                                       T2>> &m_)
          -> List<std::pair<typename X::t, std::pair<std::optional<T1>, std::optional<T2>>>> {
        if (std::holds_alternative<
                typename List<std::pair<typename X::t, T2>>::Nil>(m_.v())) {
          return map<T1, std::pair<std::optional<T1>, std::optional<T2>>>(
              [](const T1 &e0) {
                return std::make_pair(std::make_optional<T1>(e0),
                                      std::optional<T2>());
              },
              m);
        } else {
          const auto &[p0, l_] =
              std::get<typename List<std::pair<typename X::t, T2>>::Cons>(
                  m_.v());
          const auto &[k_, e_] = p0;
          auto &&_sv = X::compare(k, k_);
          if (std::holds_alternative<typename Compare<typename X::t>::LT>(
                  _sv.v())) {
            return List<std::pair<
                typename X::t,
                std::pair<std::optional<T1>, std::optional<T2>>>>::cons(
                std::make_pair(k, std::make_pair(std::make_optional<T1>(e),
                                                 std::optional<T2>())),
                combine<T1, T2>(l_value, m_));
          } else if (
              std::holds_alternative<typename Compare<typename X::t>::EQ>(
                  _sv.v())) {
            return List<std::pair<
                typename X::t,
                std::pair<std::optional<T1>, std::optional<T2>>>>::cons(
                std::make_pair(k, std::make_pair(std::make_optional<T1>(e),
                                                 std::make_optional<T2>(e_))),
                combine<T1, T2>(l_value, *l_));
          } else {
            return List<std::pair<
                typename X::t,
                std::pair<std::optional<T1>, std::optional<T2>>>>::cons(
                std::make_pair(k_, std::make_pair(std::optional<T1>(),
                                                  std::make_optional<T2>(e_))),
                _self_combine_aux(_self_combine_aux, *l_));
          }
        }
      };
      auto combine_aux = [&](const List<std::pair<typename X::t,
                                                  T2>> &m_)
          -> List<std::pair<typename X::t, std::pair<std::optional<T1>, std::optional<T2>>>> {
        return combine_aux_impl(combine_aux_impl, m_);
      };
      return combine_aux(x);
    }
  }

  template <typename T1, typename T2, typename T3>
  static T3
  fold_right_pair(const std::type_identity_t<crane::fn<T3(T1, T2, T3)>> &f,
                  const List<std::pair<T1, T2>> &l, T3 i) {
    return l.template fold_right<T3>(
        [=, f = f](const std::pair<T1, T2> &p, const T3 &x) {
          return f(p.first, p.second, x);
        },
        std::move(i));
  }

  template <typename T1, typename T2, typename T3>
  static List<std::pair<key, T3>> map2_alt(
      const std::type_identity_t<
          crane::fn<std::optional<T3>(std::optional<T1>,
                                      std::optional<T2>)>> &f,
      List<std::pair<typename X::t, T1>> m,
      const List<std::pair<typename X::t, T2>> &m_) {
    List<std::pair<typename X::t,
                   std::pair<std::optional<T1>, std::optional<T2>>>> m0 =
        combine<T1, T2>(std::move(m), m_);
    List<std::pair<typename X::t, std::optional<T3>>> m1 = map<
        std::pair<std::optional<T1>, std::optional<T2>>, std::optional<T3>>(
        [=, f = f](const std::pair<std::optional<T1>, std::optional<T2>> &p) {
          return f(p.first, p.second);
        },
        m0);
    return fold_right_pair<key, std::optional<T3>, List<std::pair<key, T3>>>(
        option_cons<T3>, m1, List<std::pair<key, T3>>::nil());
  }

  template <typename T1, typename T2>
  static std::optional<std::pair<std::optional<T1>, std::optional<T2>>>
  at_least_one(const std::optional<T1> &o, const std::optional<T2> &o_) {
    if (o.has_value()) {
      return std::make_optional<std::pair<std::optional<T1>,
                                          std::optional<T2>>>(
          std::make_pair(o, o_));
    }
    if (o_.has_value()) {
      return std::make_optional<std::pair<std::optional<T1>,
                                          std::optional<T2>>>(
          std::make_pair(o, o_));
    }
    return std::optional<std::pair<std::optional<T1>, std::optional<T2>>>();
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static std::optional<T3>
  at_least_one_then_f(F0 &&f, const std::optional<T1> &o,
                      const std::optional<T2> &o_) {
    if (o.has_value()) {
      return f(o, o_);
    }
    if (o_.has_value()) {
      return f(o, o_);
    }
    return std::optional<T3>();
  }
};

struct Z_as_OT {
  using t = Z;
  static Compare<Z> compare(const Z &x, const Z &y);
  static bool eq_dec(const Z &x, const Z &y);
};

template <Int I, OrderedType X> struct Raw {
  using key = typename X::t;

  template <typename elt> struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree<elt>> a0;
      key a1;
      elt a2;
      std::shared_ptr<tree<elt>> a3;
      typename I::t a4;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(_v) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree<elt> leaf() { return tree<elt>(Leaf{}); }

    static tree<elt> node(crane::shared_child_slot<tree<elt>> a0, key a1,
                          elt a2, crane::shared_child_slot<tree<elt>> a3,
                          typename I::t a4) {
      return tree<elt>(Node{a0.take(), std::move(a1), std::move(a2), a3.take(),
                            std::move(a4)});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a3 && _alt->a3.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree<elt>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a3 && _alt->a3.use_count() == 1) {
            _stack.push_back(std::move(_alt->a3));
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

    tree(const tree &) = default;
    tree &operator=(const tree &) = default;
    tree(tree &&) = default;
    tree &operator=(tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename T2, typename F1>
  static T2 tree_rect(T2 f, F1 &&f0, const tree<T1> &t0) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(t0.v())) {
      return f;
    } else {
      const auto &[t1, k, y, t2, t3] =
          std::get<typename tree<T1>::Node>(t0.v());
      return f0(*t1, tree_rect<T1, T2>(f, f0, *t1), k, y, *t2,
                tree_rect<T1, T2>(f, f0, *t2), t3);
    }
  }

  template <typename T1, typename T2, typename F1>
  static T2 tree_rec(T2 f, F1 &&f0, const tree<T1> &t0) {
    return tree_rect<T1, T2>(std::move(f), f0, t0);
  }

  template <typename T1> static typename I::t height(const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return I::_0;
    } else {
      const auto &[_, _, _, _, h] = std::get<typename tree<T1>::Node>(m.v());
      return h;
    }
  }

  template <typename T1> static Nat cardinal(const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return Nat::o();
    } else {
      const auto &[l, _, _, r, _] = std::get<typename tree<T1>::Node>(m.v());
      return Nat::s(cardinal<T1>(*l).add(cardinal<T1>(*r)));
    }
  }

  template <typename T1> static const tree<T1> &empty() {
    static const tree<T1> v = tree<T1>::leaf();
    return v;
  }

  template <typename T1> static bool is_empty(const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return true;
    } else {
      return false;
    }
  }

  /// The `mem` function is deciding membership. It exploits the `bst` property
  /// to achieve logarithmic complexity.
  template <typename T1> static bool mem(typename X::t x, const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return false;
    } else {
      const auto &[l, y, _, r, _] = std::get<typename tree<T1>::Node>(m.v());
      auto &&_sv = X::compare(x, y);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return mem<T1>(std::move(x), *l);
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return true;
      } else {
        return mem<T1>(std::move(x), *r);
      }
    }
  }

  template <typename T1>
  static std::optional<T1> find(typename X::t x, const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return std::optional<T1>();
    } else {
      const auto &[l, y, d, r, _] = std::get<typename tree<T1>::Node>(m.v());
      auto &&_sv = X::compare(x, y);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return find<T1>(std::move(x), *l);
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return std::make_optional<T1>(d);
      } else {
        return find<T1>(std::move(x), *r);
      }
    }
  }

  /// `create l x r` creates a node, assuming @p l and @p r to be balanced and
  /// `|height l - height r| <= 2`.
  template <typename T1>
  static tree<T1> create(const tree<T1> &l, typename X::t x, const T1 &e,
                         const tree<T1> &r) {
    return tree<T1>::node(l, std::move(x), e, r,
                          I::add(I::max(height<T1>(l), height<T1>(r)), I::_1));
  }

  /// `bal l x e r` acts as `create`, but performs one step of rebalancing if
  /// necessary, i.e. assumes `|height l - height r| <= 3`.
  template <typename T1>
  static tree<T1> assert_false(const tree<T1> &x, key x0, const T1 &x1,
                               const tree<T1> &x2) {
    return create<T1>(x, std::move(x0), x1, x2);
  }

  template <typename T1>
  static tree<T1> bal(const tree<T1> &l, typename X::t x, const T1 &d,
                      const tree<T1> &r) {
    typename I::t hl = height<T1>(l);
    typename I::t hr = height<T1>(r);
    if (I::gt_le_dec(hl, I::add(hr, I::_2))) {
      if (std::holds_alternative<typename tree<T1>::Leaf>(l.v())) {
        return assert_false<T1>(l, std::move(x), d, r);
      } else {
        const auto &[ll, lx, ld, lr, _] =
            std::get<typename tree<T1>::Node>(l.v());
        if (I::ge_lt_dec(height<T1>(*ll), height<T1>(*lr))) {
          return create<T1>(*ll, lx, ld, create<T1>(*lr, std::move(x), d, r));
        }
        auto &&_sv0 = *lr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(_sv0.v())) {
          return assert_false<T1>(l, std::move(x), d, r);
        } else {
          const auto &[lrl, lrx, lrd, lrr, _] =
              std::get<typename tree<T1>::Node>(_sv0.v());
          return create<T1>(create<T1>(*ll, lx, ld, *lrl), lrx, lrd,
                            create<T1>(*lrr, std::move(x), d, r));
        }
      }
    } else if (I::gt_le_dec(std::move(hr), I::add(std::move(hl), I::_2))) {
      if (std::holds_alternative<typename tree<T1>::Leaf>(r.v())) {
        return assert_false<T1>(l, std::move(x), d, r);
      } else {
        const auto &[rl, rx, rd, rr, _] =
            std::get<typename tree<T1>::Node>(r.v());
        if (I::ge_lt_dec(height<T1>(*rr), height<T1>(*rl))) {
          return create<T1>(create<T1>(l, std::move(x), d, *rl), rx, rd, *rr);
        }
        auto &&_sv1 = *rl;
        if (std::holds_alternative<typename tree<T1>::Leaf>(_sv1.v())) {
          return assert_false<T1>(l, std::move(x), d, r);
        } else {
          const auto &[rll, rlx, rld, rlr, _] =
              std::get<typename tree<T1>::Node>(_sv1.v());
          return create<T1>(create<T1>(l, std::move(x), d, *rll), rlx, rld,
                            create<T1>(*rlr, rx, rd, *rr));
        }
      }
    } else {
      return create<T1>(l, std::move(x), d, r);
    }
  }

  template <typename T1>
  static tree<T1> add(typename X::t x, const T1 &d, const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return tree<T1>::node(tree<T1>::leaf(), std::move(x), d, tree<T1>::leaf(),
                            I::_1);
    } else {
      const auto &[l, y, d_, r, h] = std::get<typename tree<T1>::Node>(m.v());
      auto &&_sv = X::compare(x, y);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return bal<T1>(add<T1>(std::move(x), d, *l), y, d_, *r);
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return tree<T1>::node(crane::shared_child(l), y, d,
                              crane::shared_child(r), h);
      } else {
        return bal<T1>(*l, y, d_, add<T1>(std::move(x), d, *r));
      }
    }
  }

  template <typename T1>
  static std::pair<tree<T1>, std::pair<key, T1>>
  remove_min(const tree<T1> &l, typename X::t x, const T1 &d,
             const tree<T1> &r) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(l.v())) {
      return std::make_pair(r, std::make_pair(std::move(x), d));
    } else {
      const auto &[ll, lx, ld, lr, _] =
          std::get<typename tree<T1>::Node>(l.v());
      auto [l_, m] = remove_min<T1>(*ll, lx, ld, *lr);
      return std::make_pair(bal<T1>(l_, std::move(x), d, r), std::move(m));
    }
  }

  template <typename T1>
  static tree<T1> merge(const tree<T1> &s1, const tree<T1> &s2) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(s1.v())) {
      return s2;
    } else {
      if (std::holds_alternative<typename tree<T1>::Leaf>(s2.v())) {
        return s1;
      } else {
        const auto &[l2, x2, d2, r2, _] =
            std::get<typename tree<T1>::Node>(s2.v());
        auto [s2_, p] = remove_min<T1>(*l2, x2, d2, *r2);
        auto [x, d] = std::move(p);
        return bal<T1>(s1, std::move(x), d, s2_);
      }
    }
  }

  template <typename T1>
  static tree<T1> remove(typename X::t x, const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return tree<T1>::leaf();
    } else {
      const auto &[l, y, d, r, _] = std::get<typename tree<T1>::Node>(m.v());
      auto &&_sv = X::compare(x, y);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        return bal<T1>(remove<T1>(std::move(x), *l), y, d, *r);
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return merge<T1>(*l, *r);
      } else {
        return bal<T1>(*l, y, d, remove<T1>(std::move(x), *r));
      }
    }
  }

  template <typename T1>
  static tree<T1> join(tree<T1> l, key x, T1 x0, const tree<T1> &x1) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(l.v())) {
      return add<T1>(std::move(x), x0, x1);
    } else {
      const auto &[ll, lx, ld, lr, lh] =
          std::get<typename tree<T1>::Node>(l.v());
      auto join_aux_impl =
          [&](auto &_self_join_aux, const tree<T1> &r) -> tree<T1> {
            if (std::holds_alternative<typename tree<T1>::Leaf>(r.v())) {
              return add<T1>(x, x0, l);
            } else {
              const auto &[rl, rx, rd, rr, rh] =
                  std::get<typename tree<T1>::Node>(r.v());
              if (I::gt_le_dec(lh, I::add(rh, I::_2))) {
                return bal<T1>(*ll, lx, ld, join<T1>(*lr, x, x0, r));
              }
              return I::gt_le_dec(rh, I::add(lh, I::_2))
                  ? bal<T1>(_self_join_aux(_self_join_aux, *rl), rx, rd, *rr)
                  : create<T1>(l, x, x0, r);
            }
          };
      return join_aux_impl(join_aux_impl, x1);
    }
  }

  template <typename elt> struct triple {
    tree<elt> t_left;
    std::optional<elt> t_opt;
    tree<elt> t_right;
  };

  template <typename T1>
  static triple<T1> split(typename X::t x, const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return triple<T1>{tree<T1>::leaf(), std::optional<T1>(),
                        tree<T1>::leaf()};
    } else {
      const auto &[l, y, d, r, _] = std::get<typename tree<T1>::Node>(m.v());
      auto &&_sv = X::compare(x, y);
      if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
        auto _cs = split<T1>(std::move(x), *l);
        tree<T1> ll = std::move(_cs).t_left;
        std::optional<T1> o = std::move(_cs).t_opt;
        tree<T1> rl = std::move(_cs).t_right;
        return triple<T1>{std::move(ll), std::move(o),
                          join<T1>(std::move(rl), y, d, *r)};
      } else if (
          std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        return triple<T1>{*l, std::make_optional<T1>(d), *r};
      } else {
        auto _cs = split<T1>(std::move(x), *r);
        tree<T1> rl = std::move(_cs).t_left;
        std::optional<T1> o = std::move(_cs).t_opt;
        tree<T1> rr = std::move(_cs).t_right;
        return triple<T1>{join<T1>(*l, y, d, rl), std::move(o), std::move(rr)};
      }
    }
  }

  template <typename T1>
  static tree<T1> concat(tree<T1> m1, const tree<T1> &m2) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m1.v())) {
      return m2;
    } else {
      if (std::holds_alternative<typename tree<T1>::Leaf>(m2.v())) {
        return m1;
      } else {
        const auto &[l2, x2, d2, r2, _] =
            std::get<typename tree<T1>::Node>(m2.v());
        auto [m2_, xd] = remove_min<T1>(*l2, x2, d2, *r2);
        return join<T1>(m1, std::move(xd.first), std::move(xd.second), m2_);
      }
    }
  }

  /// `elements_tree_aux acc t` catenates the elements of `t` in infix order to
  /// the list @p acc
  template <typename T1>
  static List<std::pair<key, T1>>
  elements_aux(List<std::pair<typename X::t, T1>> acc, const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return acc;
    } else {
      const auto &[l, x, d, r, _] = std::get<typename tree<T1>::Node>(m.v());
      return elements_aux<T1>(
          List<std::pair<typename X::t, T1>>::cons(
              std::make_pair(x, d), elements_aux<T1>(std::move(acc), *r)),
          *l);
    }
  }

  /// then `elements` is an instantiation with an empty `acc`
  template <typename T1>
  static List<std::pair<key, T1>> elements(const tree<T1> &m) {
    return elements_aux<T1>(List<std::pair<key, T1>>::nil(), m);
  }

  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<T2, F0 &, const typename X::t &, const T1 &,
                                   T2>
  static T2 fold(F0 &&f, const tree<T1> &m, T2 a) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return a;
    } else {
      const auto &[l, x, d, r, _] = std::get<typename tree<T1>::Node>(m.v());
      return fold<T1, T2>(f, *r, f(x, d, fold<T1, T2>(f, *l, std::move(a))));
    }
  }

  template <typename elt> struct enumeration {
    // TYPES
    struct End {};

    struct More {
      key a0;
      elt a1;
      tree<elt> a2;
      std::shared_ptr<enumeration<elt>> a3;
    };

    using variant_t = std::variant<End, More>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    enumeration() {}

    explicit enumeration(End _v) : v_(_v) {}

    explicit enumeration(More _v) : v_(std::move(_v)) {}

    static enumeration<elt> end() { return enumeration<elt>(End{}); }

    static enumeration<elt>
    more(key a0, elt a1, tree<elt> a2,
         crane::shared_child_slot<enumeration<elt>> a3) {
      return enumeration<elt>(
          More{std::move(a0), std::move(a1), std::move(a2), a3.take()});
    }

    // MANIPULATORS
    ~enumeration() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<enumeration<elt>> {
        if (auto *_alt = std::get_if<More>(&_v)) {
          if (_alt->a3 && _alt->a3.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a3);
          }
        }
        return nullptr;
      };
      std::shared_ptr<enumeration<elt>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    enumeration(const enumeration &) = default;
    enumeration &operator=(const enumeration &) = default;
    enumeration(enumeration &&) = default;
    enumeration &operator=(enumeration &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename T2, typename F1>
  static T2 enumeration_rect(T2 f, F1 &&f0, const enumeration<T1> &e) {
    if (std::holds_alternative<typename enumeration<T1>::End>(e.v())) {
      return f;
    } else {
      const auto &[k, e0, t0, e1] =
          std::get<typename enumeration<T1>::More>(e.v());
      return f0(k, e0, t0, *e1,
                enumeration_rect<T1, T2>(std::move(f), f0, *e1));
    }
  }

  template <typename T1, typename T2, typename F1>
  static T2 enumeration_rec(T2 f, F1 &&f0, const enumeration<T1> &e) {
    return enumeration_rect<T1, T2>(std::move(f), f0, e);
  }

  /// `cons m e` adds the elements of tree @p m on the head of enumeration @p e.
  template <typename T1>
  static enumeration<T1> cons(const tree<T1> &m, enumeration<T1> e) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return e;
    } else {
      const auto &[l, x, d, r, _] = std::get<typename tree<T1>::Node>(m.v());
      return cons<T1>(*l, enumeration<T1>::more(x, d, *r, std::move(e)));
    }
  }

  /// One step of comparison of elements
  template <typename T1, typename F0, typename F3>
  static bool equal_more(F0 &&cmp, typename X::t x1, const T1 &d1, F3 &&cont,
                         const enumeration<T1> &e2) {
    if (std::holds_alternative<typename enumeration<T1>::End>(e2.v())) {
      return false;
    } else {
      const auto &[x2, d2, r2, e3] =
          std::get<typename enumeration<T1>::More>(e2.v());
      auto &&_sv = X::compare(std::move(x1), x2);
      if (std::holds_alternative<typename Compare<typename X::t>::EQ>(_sv.v())) {
        if (cmp(d1, d2)) {
          return cont(cons<T1>(r2, *e3));
        }
        return false;
      } else {
        return false;
      }
    }
  }

  /// Comparison of left tree, middle element, then right tree
  template <typename T1, typename F0>
  static bool
  equal_cont(F0 &&cmp, const tree<T1> &m1,
             const std::type_identity_t<crane::fn<bool(enumeration<T1>)>> &cont,
             const enumeration<T1> &e2) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m1.v())) {
      return cont(e2);
    } else {
      const auto &[l1, x1, d1, r1, _] =
          std::get<typename tree<T1>::Node>(m1.v());
      const tree<T1> &l1_value = *l1;
      const tree<T1> &r1_value = *r1;
      return equal_cont<T1>(
          cmp,
          l1_value,
          [=, cont = cont, d1 = d1, r1_value = r1_value, x1 = x1](
              enumeration<T1> _x0) -> bool {
            return equal_more<T1>(
                cmp,
                x1,
                d1,
                [=, cmp = cmp, cont = cont, r1_value = r1_value](
                    enumeration<T1> _x0) -> bool {
                  return equal_cont<T1>(cmp, r1_value, cont, _x0);
                },
                _x0);
          },
          e2);
    }
  }

  /// Initial continuation
  template <typename T1> static bool equal_end(const enumeration<T1> &e2) {
    if (std::holds_alternative<typename enumeration<T1>::End>(e2.v())) {
      return true;
    } else {
      return false;
    }
  }

  /// The complete comparison
  template <typename T1, typename F0>
  static bool equal(F0 &&cmp, const tree<T1> &m1, const tree<T1> &m2) {
    return equal_cont<T1>(cmp, m1, equal_end<T1>,
                          cons<T1>(m2, enumeration<T1>::end()));
  }

  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<T2, F0 &, const T1 &>
  static tree<T2> map(F0 &&f, const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return tree<T2>::leaf();
    } else {
      const auto &[l, x, d, r, h] = std::get<typename tree<T1>::Node>(m.v());
      return tree<T2>::node(map<T1, T2>(f, *l), x, f(d), map<T1, T2>(f, *r), h);
    }
  }

  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<T2, F0 &, const typename X::t &, const T1 &>
  static tree<T2> mapi(F0 &&f, const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return tree<T2>::leaf();
    } else {
      const auto &[l, x, d, r, h] = std::get<typename tree<T1>::Node>(m.v());
      return tree<T2>::node(mapi<T1, T2>(f, *l), x, f(x, d),
                            mapi<T1, T2>(f, *r), h);
    }
  }

  template <typename T1, typename T2, typename F0>
  static tree<T2> map_option(F0 &&f, const tree<T1> &m) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
      return tree<T2>::leaf();
    } else {
      const auto &[l, x, d, r, _] = std::get<typename tree<T1>::Node>(m.v());
      auto _cs = f(x, d);
      if (_cs.has_value()) {
        const T2 &d_ = *_cs;
        return join<T2>(map_option<T1, T2>(f, *l), x, d_,
                        map_option<T1, T2>(f, *r));
      }
      return concat<T2>(map_option<T1, T2>(f, *l), map_option<T1, T2>(f, *r));
    }
  }

  template <typename T1, typename T2, typename T3, typename F0, typename F1,
            typename F2>
  static tree<T3> map2_opt(F0 &&f, F1 &&mapl, F2 &&mapr, const tree<T1> &m1,
                           const tree<T2> &m2) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(m1.v())) {
      return mapr(m2);
    } else {
      const auto &[l1, x1, d1, r1, _] =
          std::get<typename tree<T1>::Node>(m1.v());
      if (std::holds_alternative<typename tree<T2>::Leaf>(m2.v())) {
        return mapl(m1);
      } else {
        auto _cs = split<T2>(x1, m2);
        tree<T2> l2_ = std::move(_cs).t_left;
        std::optional<T2> o2 = std::move(_cs).t_opt;
        tree<T2> r2_ = std::move(_cs).t_right;
        auto _cs1 = f(x1, d1, std::move(o2));
        if (_cs1.has_value()) {
          const T3 &e = *_cs1;
          return join<T3>(map2_opt<T1, T2, T3>(f, mapl, mapr, *l1, l2_), x1, e,
                          map2_opt<T1, T2, T3>(f, mapl, mapr, *r1, r2_));
        }
        return concat<T3>(map2_opt<T1, T2, T3>(f, mapl, mapr, *l1, l2_),
                          map2_opt<T1, T2, T3>(f, mapl, mapr, *r1, r2_));
      }
    }
  }

  template <typename T1, typename T2, typename T3>
  static tree<T3> map2(
      std::type_identity_t<
          crane::fn<std::optional<T3>(std::optional<T1>, std::optional<T2>)>> f,
      const tree<T1> &x, const tree<T2> &x0) {
    return map2_opt<T1, T2, T3>(
        [=](key, const T1 &d, const std::optional<T2> &o) {
          return f(std::make_optional<T1>(d), o);
        },
        [=](tree<T1> _x0) -> tree<T3> {
          return map_option<T1, T3>(
              [=, f = f](key, const T1 &d) {
                return f(std::make_optional<T1>(d), std::optional<T2>());
              },
              _x0);
        },
        [=](tree<T2> _x0) -> tree<T3> {
          return map_option<T2, T3>(
              [=, f = f](key, const T2 &d_) {
                return f(std::optional<T1>(), std::make_optional<T2>(d_));
              },
              _x0);
        },
        x,
        x0);
  }

  struct Proofs {
    using MX = OrderedTypeFacts<X>;
    using PX = KeyOrderedType<X>;
    using L = Coq_Raw<X>;

    template <typename T1, typename T2, typename F0>
    static T2 fold_(F0 &&f, const tree<T1> &s, const T2 &x) {
      return L::template fold<T1, T2>(f, elements<T1>(s), x);
    }

    /// `flatten_e e` returns the list of elements of the enumeration @p e i.e.
    /// the list of elements actually compared
    template <typename T1>
    static List<std::pair<key, T1>> flatten_e(const enumeration<T1> &e) {
      if (std::holds_alternative<typename enumeration<T1>::End>(e.v())) {
        return List<std::pair<typename X::t, T1>>::nil();
      } else {
        const auto &[x, e0, t0, r] =
            std::get<typename enumeration<T1>::More>(e.v());
        return List<std::pair<typename X::t, T1>>::cons(
            std::make_pair(x, e0), elements<T1>(t0).app(flatten_e<T1>(*r)));
      }
    }
  };
};

template <Int I, OrderedType X> struct IntMake {
  using E = X;
  using Raw = Raw<I, X>;

  template <typename elt> struct bst {
    typename Raw::template tree<elt> this_;
  };

  template <typename Elt> using t = bst<Elt>;
  using key = typename E::t;

  template <typename T1> static const t<T1> &empty() {
    static const t<T1> v = bst<T1>{Raw::template empty<T1>()};
    return v;
  }

  template <typename T1> static bool is_empty(const bst<T1> &m) {
    return Raw::template is_empty<T1>(m.this_);
  }

  template <typename T1>
  static t<T1> add(typename X::t x, const T1 &e, const bst<T1> &m) {
    return bst<T1>{Raw::template add<T1>(std::move(x), e, m.this_)};
  }

  template <typename T1>
  static t<T1> remove(typename X::t x, const bst<T1> &m) {
    return bst<T1>{Raw::template remove<T1>(std::move(x), m.this_)};
  }

  template <typename T1> static bool mem(typename X::t x, const bst<T1> &m) {
    return Raw::template mem<T1>(std::move(x), m.this_);
  }

  template <typename T1>
  static std::optional<T1> find(typename X::t x, const bst<T1> &m) {
    return Raw::template find<T1>(std::move(x), m.this_);
  }

  template <typename T1, typename T2, typename F0>
  static t<T2> map(F0 &&f, const bst<T1> &m) {
    return bst<T2>{Raw::template map<T1, T2>(f, m.this_)};
  }

  template <typename T1, typename T2, typename F0>
  static t<T2> mapi(F0 &&f, const bst<T1> &m) {
    return bst<T2>{Raw::template mapi<T1, T2>(f, m.this_)};
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static t<T3> map2(F0 &&f, const bst<T1> &m, const bst<T2> &m_) {
    return bst<T3>{Raw::template map2<T1, T2, T3>(f, m.this_, m_.this_)};
  }

  template <typename T1>
  static List<std::pair<key, T1>> elements(const bst<T1> &m) {
    return Raw::template elements<T1>(m.this_);
  }

  template <typename T1> static Nat cardinal(const bst<T1> &m) {
    return Raw::template cardinal<T1>(m.this_);
  }

  template <typename T1, typename T2, typename F0>
  static T2 fold(F0 &&f, const bst<T1> &m, const T2 &i) {
    return Raw::template fold<T1, T2>(f, m.this_, i);
  }

  template <typename T1, typename F0>
  static bool equal(F0 &&cmp, const bst<T1> &m, const bst<T1> &m_) {
    return Raw::template equal<T1>(cmp, m.this_, m_.this_);
  }
};

template <OrderedType X> struct Make : IntMake<Z_as_Int, X> {};

using IM = Make<Z_as_OT>;

template <typename A> Nat raw_size(const IM::Raw::tree<A> &m) {
  return IM::Raw::cardinal<A>(m);
}

template <typename A> Nat im_size(const IM::bst<A> &m) {
  return raw_size<A>(m.this_);
}

struct Qp {
  static Nat use(const IM::t<Nat> &m);
};
