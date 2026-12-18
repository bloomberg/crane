#pragma once
/// @file
/// A module passed to a functor declares its inline customs as members: under
/// `Mapping.NatInt`, `Nat.compare` and `Nat.eq_dec` are replacement text, and
/// `MSetList.Make OrdersEx.Nat_as_OT` needs them as members of the struct
/// `Nat_as_OT` aliases, which the `OrderedType` concept asks for.

#include "crane_fn.h"
#include "saturating.h"
#include <algorithm>
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

enum class Reflect;
struct Uint;

struct Little {
  /// Successor of little-endian numbers.
  static Uint succ(const Uint &d);
};

struct Uint0;

struct Coq_Little {
  /// Successor of little-endian numbers.
  static Uint0 succ(const Uint0 &d);
};

struct NumberNotations {};

struct Bool {
  static Reflect iff_reflect(bool b);
};

enum class Reflect { REFLECTT, REFLECTF };

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  template <typename U0, typename U1>
    requires crane_convertible<A, const U0 &> &&
             crane_convertible<B, const U1 &>
  Sum(const Sum<U0, U1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Sum<U0, U1>::Inl>(_other.v())) {
            const auto &[a0] = std::get<typename Sum<U0, U1>::Inl>(_other.v());
            return Inl{[&]() -> A {
              if constexpr (crane_convertible<A, const U0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] = std::get<typename Sum<U0, U1>::Inr>(_other.v());
            return Inr{[&]() -> B {
              if constexpr (crane_convertible<B, const U1 &>) {
                return crane_convert<B>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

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

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

enum class Comparison { EQ, LT, GT };
/// For having clean interfaces after extraction, `CompareSpec` is declared in
/// Prop. For some situations, it is nonetheless useful to have a version in
/// Type. Interestingly, these two versions are equivalent.
enum class CompareSpecT { COMPEQT, COMPLTT, COMPGTT };
template <typename A = void> using CompSpecT = CompareSpecT;

struct Datatypes {
  static bool xorb(bool b1, bool b2);
  static CompareSpecT CompareSpec2Type(Comparison c);
  template <typename A>
  static CompSpecT<A> CompSpec2Type(const A &_x, const A &_x0, Comparison x);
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
  ~Uint() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Uint> {
      if (auto *_alt = std::get_if<D0>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D1>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D2>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D3>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D4>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D5>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D6>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D7>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D8>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D9>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Uint> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Uint(const Uint &) = default;
  Uint &operator=(const Uint &) = default;
  Uint(Uint &&) = default;
  Uint &operator=(Uint &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// `nzhead` removes all head zero digits.
  Uint nzhead() const {
    const Uint *cur = this;
    while (true) {
      if (std::holds_alternative<D0>(cur->v())) {
        const auto &[d0] = std::get<D0>(cur->v());
        cur = d0.get();
      } else {
        return *cur;
      }
    }
  }

  /// `unorm` : normalization of unsigned integers.
  Uint unorm() const {
    auto &&_sv = this->nzhead();
    if (std::holds_alternative<Nil>(_sv.v())) {
      return Uint::d0(Uint::nil());
    } else if (std::holds_alternative<D0>(_sv.v())) {
      const auto &[u] = std::get<D0>(_sv.v());
      return Uint::d0(crane::shared_child(u));
    } else if (std::holds_alternative<D1>(_sv.v())) {
      const auto &[u] = std::get<D1>(_sv.v());
      return Uint::d1(crane::shared_child(u));
    } else if (std::holds_alternative<D2>(_sv.v())) {
      const auto &[u] = std::get<D2>(_sv.v());
      return Uint::d2(crane::shared_child(u));
    } else if (std::holds_alternative<D3>(_sv.v())) {
      const auto &[u] = std::get<D3>(_sv.v());
      return Uint::d3(crane::shared_child(u));
    } else if (std::holds_alternative<D4>(_sv.v())) {
      const auto &[u] = std::get<D4>(_sv.v());
      return Uint::d4(crane::shared_child(u));
    } else if (std::holds_alternative<D5>(_sv.v())) {
      const auto &[u] = std::get<D5>(_sv.v());
      return Uint::d5(crane::shared_child(u));
    } else if (std::holds_alternative<D6>(_sv.v())) {
      const auto &[u] = std::get<D6>(_sv.v());
      return Uint::d6(crane::shared_child(u));
    } else if (std::holds_alternative<D7>(_sv.v())) {
      const auto &[u] = std::get<D7>(_sv.v());
      return Uint::d7(crane::shared_child(u));
    } else if (std::holds_alternative<D8>(_sv.v())) {
      const auto &[u] = std::get<D8>(_sv.v());
      return Uint::d8(crane::shared_child(u));
    } else {
      const auto &[u] = std::get<D9>(_sv.v());
      return Uint::d9(crane::shared_child(u));
    }
  }

  /// For conversions with binary numbers, it is easier to operate on
  /// little-endian numbers.
  Uint revapp(Uint d_) const {
    const Uint *cur = this;
    Uint cur_d_ = std::move(d_);
    while (true) {
      if (std::holds_alternative<Nil>(cur->v())) {
        return cur_d_;
      } else if (std::holds_alternative<D0>(cur->v())) {
        const auto &[d0] = std::get<D0>(cur->v());
        cur = d0.get();
        cur_d_ = Uint::d0(std::move(cur_d_));
      } else if (std::holds_alternative<D1>(cur->v())) {
        const auto &[d0] = std::get<D1>(cur->v());
        cur = d0.get();
        cur_d_ = Uint::d1(std::move(cur_d_));
      } else if (std::holds_alternative<D2>(cur->v())) {
        const auto &[d0] = std::get<D2>(cur->v());
        cur = d0.get();
        cur_d_ = Uint::d2(std::move(cur_d_));
      } else if (std::holds_alternative<D3>(cur->v())) {
        const auto &[d0] = std::get<D3>(cur->v());
        cur = d0.get();
        cur_d_ = Uint::d3(std::move(cur_d_));
      } else if (std::holds_alternative<D4>(cur->v())) {
        const auto &[d0] = std::get<D4>(cur->v());
        cur = d0.get();
        cur_d_ = Uint::d4(std::move(cur_d_));
      } else if (std::holds_alternative<D5>(cur->v())) {
        const auto &[d0] = std::get<D5>(cur->v());
        cur = d0.get();
        cur_d_ = Uint::d5(std::move(cur_d_));
      } else if (std::holds_alternative<D6>(cur->v())) {
        const auto &[d0] = std::get<D6>(cur->v());
        cur = d0.get();
        cur_d_ = Uint::d6(std::move(cur_d_));
      } else if (std::holds_alternative<D7>(cur->v())) {
        const auto &[d0] = std::get<D7>(cur->v());
        cur = d0.get();
        cur_d_ = Uint::d7(std::move(cur_d_));
      } else if (std::holds_alternative<D8>(cur->v())) {
        const auto &[d0] = std::get<D8>(cur->v());
        cur = d0.get();
        cur_d_ = Uint::d8(std::move(cur_d_));
      } else {
        const auto &[d0] = std::get<D9>(cur->v());
        cur = d0.get();
        cur_d_ = Uint::d9(std::move(cur_d_));
      }
    }
  }

  Uint rev() const { return this->revapp(Uint::nil()); }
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

  /// `norm` : normalization of signed integers.
  Signed_int norm() const {
    if (std::holds_alternative<Pos>(this->v())) {
      const auto &[d0] = std::get<Pos>(this->v());
      return Signed_int::pos(d0.unorm());
    } else {
      const auto &[d0] = std::get<Neg>(this->v());
      auto &&_sv0 = d0.nzhead();
      if (std::holds_alternative<Uint::Nil>(_sv0.v())) {
        return Signed_int::pos(Uint::d0(Uint::nil()));
      } else if (std::holds_alternative<Uint::D0>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D0>(_sv0.v());
        return Signed_int::neg(Uint::d0(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D1>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D1>(_sv0.v());
        return Signed_int::neg(Uint::d1(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D2>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D2>(_sv0.v());
        return Signed_int::neg(Uint::d2(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D3>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D3>(_sv0.v());
        return Signed_int::neg(Uint::d3(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D4>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D4>(_sv0.v());
        return Signed_int::neg(Uint::d4(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D5>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D5>(_sv0.v());
        return Signed_int::neg(Uint::d5(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D6>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D6>(_sv0.v());
        return Signed_int::neg(Uint::d6(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D7>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D7>(_sv0.v());
        return Signed_int::neg(Uint::d7(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint::D8>(_sv0.v())) {
        const auto &[u] = std::get<Uint::D8>(_sv0.v());
        return Signed_int::neg(Uint::d8(crane::shared_child(u)));
      } else {
        const auto &[u] = std::get<Uint::D9>(_sv0.v());
        return Signed_int::neg(Uint::d9(crane::shared_child(u)));
      }
    }
  }
};

/// Unsigned integers are just lists of digits. For instance, sixteen is (D1 (D0
/// Nil)).
struct Uint0 {
  // TYPES
  struct Nil0 {};

  struct D10 {
    std::shared_ptr<Uint0> a0;
  };

  struct D11 {
    std::shared_ptr<Uint0> a0;
  };

  struct D12 {
    std::shared_ptr<Uint0> a0;
  };

  struct D13 {
    std::shared_ptr<Uint0> a0;
  };

  struct D14 {
    std::shared_ptr<Uint0> a0;
  };

  struct D15 {
    std::shared_ptr<Uint0> a0;
  };

  struct D16 {
    std::shared_ptr<Uint0> a0;
  };

  struct D17 {
    std::shared_ptr<Uint0> a0;
  };

  struct D18 {
    std::shared_ptr<Uint0> a0;
  };

  struct D19 {
    std::shared_ptr<Uint0> a0;
  };

  struct Da {
    std::shared_ptr<Uint0> a0;
  };

  struct Db {
    std::shared_ptr<Uint0> a0;
  };

  struct Dc {
    std::shared_ptr<Uint0> a0;
  };

  struct Dd {
    std::shared_ptr<Uint0> a0;
  };

  struct De {
    std::shared_ptr<Uint0> a0;
  };

  struct Df {
    std::shared_ptr<Uint0> a0;
  };

  using variant_t = std::variant<Nil0, D10, D11, D12, D13, D14, D15, D16, D17,
                                 D18, D19, Da, Db, Dc, Dd, De, Df>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Uint0() {}

  explicit Uint0(Nil0 _v) : v_(_v) {}

  explicit Uint0(D10 _v) : v_(std::move(_v)) {}

  explicit Uint0(D11 _v) : v_(std::move(_v)) {}

  explicit Uint0(D12 _v) : v_(std::move(_v)) {}

  explicit Uint0(D13 _v) : v_(std::move(_v)) {}

  explicit Uint0(D14 _v) : v_(std::move(_v)) {}

  explicit Uint0(D15 _v) : v_(std::move(_v)) {}

  explicit Uint0(D16 _v) : v_(std::move(_v)) {}

  explicit Uint0(D17 _v) : v_(std::move(_v)) {}

  explicit Uint0(D18 _v) : v_(std::move(_v)) {}

  explicit Uint0(D19 _v) : v_(std::move(_v)) {}

  explicit Uint0(Da _v) : v_(std::move(_v)) {}

  explicit Uint0(Db _v) : v_(std::move(_v)) {}

  explicit Uint0(Dc _v) : v_(std::move(_v)) {}

  explicit Uint0(Dd _v) : v_(std::move(_v)) {}

  explicit Uint0(De _v) : v_(std::move(_v)) {}

  explicit Uint0(Df _v) : v_(std::move(_v)) {}

  static Uint0 nil0() { return Uint0(Nil0{}); }

  static Uint0 d10(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D10{a0.take()});
  }

  static Uint0 d11(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D11{a0.take()});
  }

  static Uint0 d12(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D12{a0.take()});
  }

  static Uint0 d13(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D13{a0.take()});
  }

  static Uint0 d14(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D14{a0.take()});
  }

  static Uint0 d15(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D15{a0.take()});
  }

  static Uint0 d16(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D16{a0.take()});
  }

  static Uint0 d17(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D17{a0.take()});
  }

  static Uint0 d18(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D18{a0.take()});
  }

  static Uint0 d19(crane::shared_child_slot<Uint0> a0) {
    return Uint0(D19{a0.take()});
  }

  static Uint0 da(crane::shared_child_slot<Uint0> a0) {
    return Uint0(Da{a0.take()});
  }

  static Uint0 db(crane::shared_child_slot<Uint0> a0) {
    return Uint0(Db{a0.take()});
  }

  static Uint0 dc(crane::shared_child_slot<Uint0> a0) {
    return Uint0(Dc{a0.take()});
  }

  static Uint0 dd(crane::shared_child_slot<Uint0> a0) {
    return Uint0(Dd{a0.take()});
  }

  static Uint0 de(crane::shared_child_slot<Uint0> a0) {
    return Uint0(De{a0.take()});
  }

  static Uint0 df(crane::shared_child_slot<Uint0> a0) {
    return Uint0(Df{a0.take()});
  }

  // MANIPULATORS
  ~Uint0() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Uint0> {
      if (auto *_alt = std::get_if<D10>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D11>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D12>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D13>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D14>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D15>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D16>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D17>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D18>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<D19>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<Da>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<Db>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<Dc>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<Dd>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<De>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<Df>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Uint0> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Uint0(const Uint0 &) = default;
  Uint0 &operator=(const Uint0 &) = default;
  Uint0(Uint0 &&) = default;
  Uint0 &operator=(Uint0 &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// `nzhead` removes all head zero digits.
  Uint0 nzhead0() const {
    const Uint0 *cur = this;
    while (true) {
      if (std::holds_alternative<D10>(cur->v())) {
        const auto &[d0] = std::get<D10>(cur->v());
        cur = d0.get();
      } else {
        return *cur;
      }
    }
  }

  /// `unorm` : normalization of unsigned integers.
  Uint0 unorm0() const {
    auto &&_sv = this->nzhead0();
    if (std::holds_alternative<Nil0>(_sv.v())) {
      return Uint0::d10(Uint0::nil0());
    } else if (std::holds_alternative<D10>(_sv.v())) {
      const auto &[u] = std::get<D10>(_sv.v());
      return Uint0::d10(crane::shared_child(u));
    } else if (std::holds_alternative<D11>(_sv.v())) {
      const auto &[u] = std::get<D11>(_sv.v());
      return Uint0::d11(crane::shared_child(u));
    } else if (std::holds_alternative<D12>(_sv.v())) {
      const auto &[u] = std::get<D12>(_sv.v());
      return Uint0::d12(crane::shared_child(u));
    } else if (std::holds_alternative<D13>(_sv.v())) {
      const auto &[u] = std::get<D13>(_sv.v());
      return Uint0::d13(crane::shared_child(u));
    } else if (std::holds_alternative<D14>(_sv.v())) {
      const auto &[u] = std::get<D14>(_sv.v());
      return Uint0::d14(crane::shared_child(u));
    } else if (std::holds_alternative<D15>(_sv.v())) {
      const auto &[u] = std::get<D15>(_sv.v());
      return Uint0::d15(crane::shared_child(u));
    } else if (std::holds_alternative<D16>(_sv.v())) {
      const auto &[u] = std::get<D16>(_sv.v());
      return Uint0::d16(crane::shared_child(u));
    } else if (std::holds_alternative<D17>(_sv.v())) {
      const auto &[u] = std::get<D17>(_sv.v());
      return Uint0::d17(crane::shared_child(u));
    } else if (std::holds_alternative<D18>(_sv.v())) {
      const auto &[u] = std::get<D18>(_sv.v());
      return Uint0::d18(crane::shared_child(u));
    } else if (std::holds_alternative<D19>(_sv.v())) {
      const auto &[u] = std::get<D19>(_sv.v());
      return Uint0::d19(crane::shared_child(u));
    } else if (std::holds_alternative<Da>(_sv.v())) {
      const auto &[u] = std::get<Da>(_sv.v());
      return Uint0::da(crane::shared_child(u));
    } else if (std::holds_alternative<Db>(_sv.v())) {
      const auto &[u] = std::get<Db>(_sv.v());
      return Uint0::db(crane::shared_child(u));
    } else if (std::holds_alternative<Dc>(_sv.v())) {
      const auto &[u] = std::get<Dc>(_sv.v());
      return Uint0::dc(crane::shared_child(u));
    } else if (std::holds_alternative<Dd>(_sv.v())) {
      const auto &[u] = std::get<Dd>(_sv.v());
      return Uint0::dd(crane::shared_child(u));
    } else if (std::holds_alternative<De>(_sv.v())) {
      const auto &[u] = std::get<De>(_sv.v());
      return Uint0::de(crane::shared_child(u));
    } else {
      const auto &[u] = std::get<Df>(_sv.v());
      return Uint0::df(crane::shared_child(u));
    }
  }

  /// For conversions with binary numbers, it is easier to operate on
  /// little-endian numbers.
  Uint0 revapp0(Uint0 d_) const {
    const Uint0 *cur = this;
    Uint0 cur_d_ = std::move(d_);
    while (true) {
      if (std::holds_alternative<Nil0>(cur->v())) {
        return cur_d_;
      } else if (std::holds_alternative<D10>(cur->v())) {
        const auto &[d0] = std::get<D10>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::d10(std::move(cur_d_));
      } else if (std::holds_alternative<D11>(cur->v())) {
        const auto &[d0] = std::get<D11>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::d11(std::move(cur_d_));
      } else if (std::holds_alternative<D12>(cur->v())) {
        const auto &[d0] = std::get<D12>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::d12(std::move(cur_d_));
      } else if (std::holds_alternative<D13>(cur->v())) {
        const auto &[d0] = std::get<D13>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::d13(std::move(cur_d_));
      } else if (std::holds_alternative<D14>(cur->v())) {
        const auto &[d0] = std::get<D14>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::d14(std::move(cur_d_));
      } else if (std::holds_alternative<D15>(cur->v())) {
        const auto &[d0] = std::get<D15>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::d15(std::move(cur_d_));
      } else if (std::holds_alternative<D16>(cur->v())) {
        const auto &[d0] = std::get<D16>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::d16(std::move(cur_d_));
      } else if (std::holds_alternative<D17>(cur->v())) {
        const auto &[d0] = std::get<D17>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::d17(std::move(cur_d_));
      } else if (std::holds_alternative<D18>(cur->v())) {
        const auto &[d0] = std::get<D18>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::d18(std::move(cur_d_));
      } else if (std::holds_alternative<D19>(cur->v())) {
        const auto &[d0] = std::get<D19>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::d19(std::move(cur_d_));
      } else if (std::holds_alternative<Da>(cur->v())) {
        const auto &[d0] = std::get<Da>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::da(std::move(cur_d_));
      } else if (std::holds_alternative<Db>(cur->v())) {
        const auto &[d0] = std::get<Db>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::db(std::move(cur_d_));
      } else if (std::holds_alternative<Dc>(cur->v())) {
        const auto &[d0] = std::get<Dc>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::dc(std::move(cur_d_));
      } else if (std::holds_alternative<Dd>(cur->v())) {
        const auto &[d0] = std::get<Dd>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::dd(std::move(cur_d_));
      } else if (std::holds_alternative<De>(cur->v())) {
        const auto &[d0] = std::get<De>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::de(std::move(cur_d_));
      } else {
        const auto &[d0] = std::get<Df>(cur->v());
        cur = d0.get();
        cur_d_ = Uint0::df(std::move(cur_d_));
      }
    }
  }

  Uint0 rev0() const { return this->revapp0(Uint0::nil0()); }
};

/// For signed integers, we use two constructors `Pos` and `Neg`.
struct Signed_int0 {
  // TYPES
  struct Pos0 {
    Uint0 d;
  };

  struct Neg0 {
    Uint0 d;
  };

  using variant_t = std::variant<Pos0, Neg0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Signed_int0() {}

  explicit Signed_int0(Pos0 _v) : v_(std::move(_v)) {}

  explicit Signed_int0(Neg0 _v) : v_(std::move(_v)) {}

  static Signed_int0 pos0(Uint0 d) { return Signed_int0(Pos0{std::move(d)}); }

  static Signed_int0 neg0(Uint0 d) { return Signed_int0(Neg0{std::move(d)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  /// `norm` : normalization of signed integers.
  Signed_int0 norm0() const {
    if (std::holds_alternative<Pos0>(this->v())) {
      const auto &[d0] = std::get<Pos0>(this->v());
      return Signed_int0::pos0(d0.unorm0());
    } else {
      const auto &[d0] = std::get<Neg0>(this->v());
      auto &&_sv0 = d0.nzhead0();
      if (std::holds_alternative<Uint0::Nil0>(_sv0.v())) {
        return Signed_int0::pos0(Uint0::d10(Uint0::nil0()));
      } else if (std::holds_alternative<Uint0::D10>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::D10>(_sv0.v());
        return Signed_int0::neg0(Uint0::d10(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::D11>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::D11>(_sv0.v());
        return Signed_int0::neg0(Uint0::d11(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::D12>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::D12>(_sv0.v());
        return Signed_int0::neg0(Uint0::d12(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::D13>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::D13>(_sv0.v());
        return Signed_int0::neg0(Uint0::d13(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::D14>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::D14>(_sv0.v());
        return Signed_int0::neg0(Uint0::d14(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::D15>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::D15>(_sv0.v());
        return Signed_int0::neg0(Uint0::d15(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::D16>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::D16>(_sv0.v());
        return Signed_int0::neg0(Uint0::d16(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::D17>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::D17>(_sv0.v());
        return Signed_int0::neg0(Uint0::d17(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::D18>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::D18>(_sv0.v());
        return Signed_int0::neg0(Uint0::d18(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::D19>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::D19>(_sv0.v());
        return Signed_int0::neg0(Uint0::d19(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::Da>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::Da>(_sv0.v());
        return Signed_int0::neg0(Uint0::da(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::Db>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::Db>(_sv0.v());
        return Signed_int0::neg0(Uint0::db(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::Dc>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::Dc>(_sv0.v());
        return Signed_int0::neg0(Uint0::dc(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::Dd>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::Dd>(_sv0.v());
        return Signed_int0::neg0(Uint0::dd(crane::shared_child(u)));
      } else if (std::holds_alternative<Uint0::De>(_sv0.v())) {
        const auto &[u] = std::get<Uint0::De>(_sv0.v());
        return Signed_int0::neg0(Uint0::de(crane::shared_child(u)));
      } else {
        const auto &[u] = std::get<Uint0::Df>(_sv0.v());
        return Signed_int0::neg0(Uint0::df(crane::shared_child(u)));
      }
    }
  }
};

struct Basics {
  /// The `flip` combinator reverses the first two arguments of a function.
  template <typename A, typename B, typename C, typename F>
    requires std::is_invocable_r_v<C, F &, const A &, const B &>
  static C flip(F &&f, const B &x, const A &y);
};

/// A proposition is decidable whenever it is reflected by a boolean.
struct Decidable {
  bool Decidable_witness;
};

struct Uint1;
struct Signed_int1;
template <typename M>
concept OrderedType = requires {
  typename M::t;
  {
    M::compare(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<Comparison>;
  {
    M::eq_dec(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
};
template <typename M>
concept OrderedType_ = requires {
  typename M::t;
  {
    M::compare(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<Comparison>;
  {
    M::eq_dec(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<bool>;
};

/// From `OrderedType` To `OrderedTypeFull` (adding `<=`).
template <OrderedType_ O> struct OT_to_Full {
  using t = typename O::t;

  static Comparison compare(t x, t x0) {
    return O::compare(std::move(x), std::move(x0));
  }

  static bool eq_dec(t x, t x0) {
    return O::eq_dec(std::move(x), std::move(x0));
  }
};

struct Uint1 {
  // TYPES
  struct UIntDecimal {
    Uint u;
  };

  struct UIntHexadecimal {
    Uint0 u;
  };

  using variant_t = std::variant<UIntDecimal, UIntHexadecimal>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Uint1() {}

  explicit Uint1(UIntDecimal _v) : v_(std::move(_v)) {}

  explicit Uint1(UIntHexadecimal _v) : v_(std::move(_v)) {}

  static Uint1 uintdecimal(Uint u) { return Uint1(UIntDecimal{std::move(u)}); }

  static Uint1 uinthexadecimal(Uint0 u) {
    return Uint1(UIntHexadecimal{std::move(u)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct Signed_int1 {
  // TYPES
  struct IntDecimal {
    Signed_int i;
  };

  struct IntHexadecimal {
    Signed_int0 i;
  };

  using variant_t = std::variant<IntDecimal, IntHexadecimal>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Signed_int1() {}

  explicit Signed_int1(IntDecimal _v) : v_(std::move(_v)) {}

  explicit Signed_int1(IntHexadecimal _v) : v_(std::move(_v)) {}

  static Signed_int1 intdecimal(Signed_int i) {
    return Signed_int1(IntDecimal{std::move(i)});
  }

  static Signed_int1 inthexadecimal(Signed_int0 i) {
    return Signed_int1(IntHexadecimal{std::move(i)});
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

template <OrderedType OT> struct OT_to_OrderTac {
  using OTF = OT_to_Full<OT>;

  struct TO {
    using t = typename OTF::t;

    static Comparison compare(t x, t x0) {
      return OTF::compare(std::move(x), std::move(x0));
    }

    static bool eq_dec(t x, t x0) {
      return OTF::eq_dec(std::move(x), std::move(x0));
    }
  };
};

template <OrderedType O> struct OrderedTypeLists {};

/// Implementation of `NAxiomsSig` by `nat`.
template <typename M>
concept PrivateBitwiseSpec = true;

struct Nat {
  /// This file is meant to be used as a whole module, without importing it,
  /// leading to qualified definitions (e.g. Nat.pred).
  using t = uint64_t;
  static constexpr uint64_t zero = 0;
  static constexpr uint64_t one = 1;
  static constexpr uint64_t two = 2;
  static uint64_t succ(uint64_t x);
  static uint64_t pred(uint64_t eta0_);
  static uint64_t add(uint64_t eta0_, uint64_t eta1_);
  static uint64_t double_(uint64_t eta0_);
  static uint64_t mul(uint64_t eta0_, uint64_t eta1_);
  static uint64_t sub(uint64_t eta0_, uint64_t eta1_);
  static bool eqb(uint64_t eta0_, uint64_t eta1_);
  static bool leb(uint64_t eta0_, uint64_t eta1_);
  static bool ltb(uint64_t eta0_, uint64_t eta1_);
  static Comparison compare(uint64_t eta0_, uint64_t eta1_);
  static uint64_t max(uint64_t eta0_, uint64_t eta1_);
  static uint64_t min(uint64_t eta0_, uint64_t eta1_);
  static bool even(uint64_t n);
  static bool odd(uint64_t n);
  static uint64_t pow(uint64_t n, uint64_t m);
  static uint64_t tail_add(uint64_t n, uint64_t m);
  /// `tail_addmul r n m` is `r + n * m`.
  static uint64_t tail_addmul(uint64_t r, uint64_t n, uint64_t m);
  static uint64_t tail_mul(uint64_t n, uint64_t m);
  static uint64_t of_uint_acc(const Uint &d, uint64_t acc);
  static uint64_t of_uint(const Uint &d);
  static uint64_t of_hex_uint_acc(const Uint0 &d, uint64_t acc);
  static uint64_t of_hex_uint(const Uint0 &d);
  static uint64_t of_num_uint(const Uint1 &d);
  static Uint to_little_uint(uint64_t n, Uint acc);
  static Uint to_uint(uint64_t n);
  static Uint0 to_little_hex_uint(uint64_t n, Uint0 acc);
  static Uint0 to_hex_uint(uint64_t n);
  static Uint1 to_num_uint(uint64_t n);
  static Uint1 to_num_hex_uint(uint64_t n);
  static std::optional<uint64_t> of_int(const Signed_int &d);
  static std::optional<uint64_t> of_hex_int(const Signed_int0 &d);
  static std::optional<uint64_t> of_num_int(const Signed_int1 &d);
  static Signed_int to_int(uint64_t n);
  static Signed_int0 to_hex_int(uint64_t n);
  static Signed_int1 to_num_int(uint64_t n);
  /// This division is linear and tail-recursive. In `Nat::divmod`, @p y is the
  /// predecessor of the actual divisor, and @p u is @p y minus the real
  /// remainder.
  static std::pair<uint64_t, uint64_t> divmod(uint64_t x, uint64_t y,
                                              uint64_t q, uint64_t u);
  static uint64_t div(uint64_t eta0_, uint64_t eta1_);
  static uint64_t modulo(uint64_t eta0_, uint64_t eta1_);
  /// We use Euclid algorithm, which is normally not structural, but Rocq is now
  /// clever enough to accept this (behind modulo there is a subtraction, which
  /// now preserves being a subterm).
  static uint64_t gcd(uint64_t a, uint64_t b);
  static uint64_t square(uint64_t n);
  /// The following square root function is linear (and tail-recursive). With
  /// Peano representation, we can't do better. For faster algorithm, see
  /// Psqrt/Zsqrt/Nsqrt...
  ///
  /// We search the square root of n = k + p^2 + (q - r) with q = 2p and
  /// 0\<=r\<=q. We start with p=q=r=0, hence looking for the square root of n =
  /// k. Then we progressively decrease k and r. When k = S k' and r=0, it means
  /// we can use (S p) as new sqrt candidate, since (S k')+p^2+2p = k'+(S p)^2.
  /// When k reaches 0, we have found the biggest p^2 square contained in n,
  /// hence the square root of n is p.
  static uint64_t sqrt_iter(uint64_t k, uint64_t p, uint64_t q, uint64_t r);
  static uint64_t sqrt(uint64_t n);
  /// This base-2 logarithm is linear and tail-recursive.
  ///
  /// In `Nat::log2_iter`, we maintain the logarithm @p p of the counter @p q,
  /// while @p r is the distance between @p q and the next power of 2, more
  /// precisely `q + S r = 2^(S p)` and `r<2^p`. At each recursive call, @p q
  /// goes up while @p r goes down. When @p r is 0, we know that @p q has almost
  /// reached a power of 2, and we increase @p p at the next call, while
  /// resetting @p r to @p q.
  ///
  /// Graphically (numbers are @p q, stars are @p r) :
  ///
  /// @code
  ///                     10
  ///                   9
  ///                 8
  ///               7   *
  ///             6       *
  ///           5           ...
  ///         4
  ///       3   *
  ///     2       *
  ///   1   *       *
  /// 0   *   *       *
  /// @endcode
  ///
  /// We stop when @p k, the global downward counter reaches 0. At that moment,
  /// @p q is the number we're considering (since `k+q` is invariant), and @p p
  /// its logarithm.
  static uint64_t log2_iter(uint64_t k, uint64_t p, uint64_t q, uint64_t r);
  static uint64_t log2(uint64_t n);
  /// We provide here some bitwise operations for unary numbers. Some might be
  /// really naive, they are just there for fulfilling the same interface as
  /// other for natural representations. As soon as binary representations such
  /// as NArith are available, it is clearly better to convert to/from them and
  /// use their ops.
  static uint64_t div2(uint64_t n);
  static bool testbit(uint64_t a, uint64_t n);
  static uint64_t shiftl(uint64_t a, uint64_t n);
  static uint64_t shiftr(uint64_t a, uint64_t n);

  template <typename F>
  static uint64_t bitwise(F &&op, uint64_t n, uint64_t a, uint64_t b) {
    if (n == 0) {
      return 0;
    }
    uint64_t n_ = n - 1;
    return (op(odd(a), odd(b)) ? UINT64_C(1) : UINT64_C(0)) +
           2 * bitwise(op, n_, div2(a), div2(b));
  }

  static uint64_t land(uint64_t a, uint64_t b);
  static uint64_t lor(uint64_t a, uint64_t b);
  static uint64_t ldiff(uint64_t a, uint64_t b);
  static uint64_t lxor(uint64_t a, uint64_t b);
  using NumberNotations = NumberNotations;

  /// Recursion function.
  template <typename A, typename F> static A recursion(A x, F &&s, uint64_t n) {
    if (n == 0) {
      return x;
    }
    uint64_t n0 = n - 1;
    return s(n0, recursion<A>(std::move(x), s, n0));
  }

  static Decidable Decidable_eq_nat(uint64_t x, uint64_t y);
  static Decidable Decidable_le_nat(uint64_t x, uint64_t y);
  static bool eq_dec(uint64_t eta0_, uint64_t eta1_);
  static Reflect leb_spec0(uint64_t x, uint64_t y);
  static Reflect ltb_spec0(uint64_t x, uint64_t y);

  template <typename X, typename A, typename F>
    requires std::is_invocable_r_v<A, const F &, X &&, crane::fn<A(X)>>
  static A
  measure_right_induction(std::type_identity_t<crane::fn<uint64_t(X)>> f,
                          uint64_t, F &&iH, const X &x) {
    uint64_t t0 = f(x);
    auto f0_impl = [=, f = std::move(f)](auto &_self_f0, uint64_t, X y) -> A {
      return iH(std::move(y), [=, f = f](const X &y_) {
        uint64_t y0 = f(y_);
        return _self_f0(_self_f0, y0, y_);
      });
    };
    X y1 = x;
    return f0_impl(f0_impl, t0, std::move(y1));
  }

  template <typename X, typename A, typename F, typename G>
  static A measure_left_induction(F &&f, uint64_t _x, G &&iH, const X &x) {
    return measure_right_induction<X, A>(f, _x, iH, x);
  }

  template <typename X, typename A, typename F>
  static A measure_induction(
      F &&f, const std::type_identity_t<crane::fn<A(X, crane::fn<A(X)>)>> &iH,
      const X &x) {
    return measure_right_induction<X, A>(
        f,
        0,
        [=, iH = iH](const X &y, const crane::fn<A(X)> &iH_) {
          return iH(y, [=, iH_ = iH_](const X &y0) { return iH_(y0); });
        },
        x);
  }

  struct Private_Dec {
    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, uint64_t &, uint64_t, const P &>
    static P max_case_strong(uint64_t n, uint64_t m, F &&compat, const P &hl,
                             const P &hr) {
      CompareSpecT c = Datatypes::CompSpec2Type<uint64_t>(
          n, m,
          n < m ? Comparison::LT : (m < n ? Comparison::GT : Comparison::EQ));
      switch (c) {
      case CompareSpecT::COMPGTT: {
        return compat(n, std::max(n, m), hl);
      }
      default: {
        return compat(m, std::max(n, m), hr);
      }
      }
    }

    template <typename P, typename F>
    static P max_case(uint64_t n, uint64_t m, F &&x, const P &x0, const P &x1) {
      return max_case_strong<P>(
          n,
          m,
          x,
          [=, x0 = x0]() { return x0; }(),
          [=, x1 = x1]() { return x1; }());
    }

    static bool max_dec(uint64_t n, uint64_t m);

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, uint64_t &, uint64_t, const P &>
    static P min_case_strong(uint64_t n, uint64_t m, F &&compat, const P &hl,
                             const P &hr) {
      CompareSpecT c = Datatypes::CompSpec2Type<uint64_t>(
          n, m,
          n < m ? Comparison::LT : (m < n ? Comparison::GT : Comparison::EQ));
      switch (c) {
      case CompareSpecT::COMPGTT: {
        return compat(m, std::min(n, m), hr);
      }
      default: {
        return compat(n, std::min(n, m), hl);
      }
      }
    }

    template <typename P, typename F>
    static P min_case(uint64_t n, uint64_t m, F &&x, const P &x0, const P &x1) {
      return min_case_strong<P>(
          n,
          m,
          x,
          [=, x0 = x0]() { return x0; }(),
          [=, x1 = x1]() { return x1; }());
    }

    static bool min_dec(uint64_t n, uint64_t m);
  };

  template <typename P>
  static P max_case_strong(uint64_t n, uint64_t m, const P &x, const P &x0) {
    return Private_Dec::max_case_strong<P>(
        n,
        m,
        [](uint64_t, uint64_t, P x1) { return x1; },
        x,
        x0);
  }

  template <typename P>
  static P max_case(uint64_t n, uint64_t m, const P &x, const P &x0) {
    return max_case_strong<P>(
        n,
        m,
        [=, x = x]() { return x; }(),
        [=, x0 = x0]() { return x0; }());
  }

  static bool max_dec(uint64_t n, uint64_t m);

  template <typename P>
  static P min_case_strong(uint64_t n, uint64_t m, const P &x, const P &x0) {
    return Private_Dec::min_case_strong<P>(
        n,
        m,
        [](uint64_t, uint64_t, P x1) { return x1; },
        x,
        x0);
  }

  template <typename P>
  static P min_case(uint64_t n, uint64_t m, const P &x, const P &x0) {
    return min_case_strong<P>(
        n,
        m,
        [=, x = x]() { return x; }(),
        [=, x0 = x0]() { return x0; }());
  }

  static bool min_dec(uint64_t n, uint64_t m);

  template <typename A, typename P, typename F, typename G>
  static P iter_rect(F &&f, A a, P h0, G &&hS, uint64_t n) {
    if (n == 0) {
      return h0;
    }
    uint64_t n0 = n - 1;
    return hS(
        n0,
        [&]() {
          auto f0_impl = [&](auto &_self_f0, uint64_t n1) -> A {
            if (n1 == 0) {
              return a;
            }
            uint64_t n2 = n1 - 1;
            return f(_self_f0(_self_f0, n2));
          };
          auto f0 = [&](uint64_t n1) -> A { return f0_impl(f0_impl, n1); };
          return f0(n0);
        }(),
        iter_rect<A, P>(f, a, std::move(h0), hS, n0));
  }

  struct PrivateImplementsBitwiseSpec {
    static inline const crane::obj div2_double = crane::obj();
    static inline const crane::obj div2_succ_double = crane::obj();
    static inline const crane::obj testbit_odd_0 = crane::obj();
    static inline const crane::obj testbit_even_0 = crane::obj();
    static inline const crane::obj shiftl_spec_low = crane::obj();
    static inline const crane::obj div2_bitwise = crane::obj();
    static inline const crane::obj odd_bitwise = crane::obj();
    static inline const crane::obj testbit_bitwise_1 = crane::obj();
    static inline const crane::obj testbit_bitwise_2 = crane::obj();
    static inline const crane::obj land_spec = crane::obj();
    static inline const crane::obj ldiff_spec = crane::obj();
    static inline const crane::obj lor_spec = crane::obj();
    static inline const crane::obj lxor_spec = crane::obj();
    static inline const crane::obj div2_spec = crane::obj();
    /// Aliases with extra dummy hypothesis, to fulfil the interface.
    static inline const crane::obj testbit_odd_succ = crane::obj();
    static inline const crane::obj testbit_even_succ = crane::obj();
    static inline const crane::obj testbit_neg_r = crane::obj();
    static inline const crane::obj shiftl_spec_high = crane::obj();
    static inline const crane::obj shiftr_spec = crane::obj();
  };

  static_assert(PrivateBitwiseSpec<PrivateImplementsBitwiseSpec>);
  static uint64_t sqrt_up(uint64_t a);
  static uint64_t log2_up(uint64_t a);

  struct Private_NLcmProp {
    static uint64_t lcm(uint64_t a, uint64_t b);
  };

  static uint64_t lcm(uint64_t a, uint64_t b);
  static Reflect eqb_spec(uint64_t x, uint64_t y);
  static uint64_t b2n(bool b);
  static uint64_t setbit(uint64_t a, uint64_t n);
  static uint64_t clearbit(uint64_t a, uint64_t n);
  static uint64_t ones(uint64_t n);
  static uint64_t lnot(uint64_t a, uint64_t n);
  /// Additional results about `Nat::Even` and `Nat::Odd`.
  static bool Even_Odd_dec(uint64_t n);
  /// additional versions of parity predicates in `Type` useful for eliminating
  /// into `Type`, but still with opaque proofs.
  using EvenT = uint64_t;
  using OddT = uint64_t;
  [[gnu::used]] static inline const EvenT EvenT_0 = UINT64_C(0);
  static EvenT EvenT_2(uint64_t _x, uint64_t h0);
  [[gnu::used]] static inline const OddT OddT_1 = UINT64_C(0);
  static OddT OddT_2(uint64_t _x, uint64_t h0);
  static OddT EvenT_S_OddT(uint64_t _x, uint64_t h);
  static EvenT OddT_S_EvenT(uint64_t _x, uint64_t h);
  static EvenT even_EvenT(uint64_t n);
  static OddT odd_OddT(uint64_t n);
  static EvenT Even_EvenT(uint64_t x);
  static OddT Odd_OddT(uint64_t x);
  static Sum<EvenT, OddT> EvenT_OddT_dec(uint64_t n);

  template <typename P, typename Q, typename F, typename G>
  static P OddT_EvenT_rect(F &&hQP, const Q &hQ0, G &&hPQ, uint64_t n0,
                           uint64_t h) {
    // Precondition: n == (2 * m + 1)
    if (n0 == 0) {
      const uint64_t &x = h;
      if (x == 0) {
        throw std::logic_error("absurd case");
      }
      throw std::logic_error("absurd case");
    }
    uint64_t n = n0 - 1;
    if (n == 0) {
      return hQP(UINT64_C(0), EvenT_0, hQ0);
    }
    uint64_t n1 = n - 1;
    uint64_t hES = OddT_S_EvenT(n1 + 1, h);
    uint64_t hO = EvenT_S_OddT(n1, hES);
    return hQP(n1 + 1, hES,
               hPQ(n1, hO, OddT_EvenT_rect<P, Q>(hQP, hQ0, hPQ, n1, hO)));
  }

  template <typename P, typename Q, typename F, typename G>
  static Q EvenT_OddT_rect(F &&hQP, Q hQ0, G &&hPQ, uint64_t n0, uint64_t hES) {
    // Precondition: n == (2 * m)
    if (n0 == 0) {
      return hQ0;
    }
    uint64_t n = n0 - 1;
    uint64_t hO = EvenT_S_OddT(n, hES);
    return hPQ(n, hO, OddT_EvenT_rect<P, Q>(hQP, hQ0, hPQ, n, hO));
  }
};

template <OrderedType_ O> struct OrderedTypeFacts {
  using OrderTac = OT_to_OrderTac<O>;

  /// For compatibility reasons.
  static bool eq_dec(typename O::t x, typename O::t x0) {
    return O::eq_dec(std::move(x), std::move(x0));
  }

  static bool lt_dec(typename O::t x, typename O::t y) {
    CompareSpecT c = Datatypes::template CompSpec2Type<typename O::t>(
        x, y, O::compare(x, y));
    switch (c) {
    case CompareSpecT::COMPLTT: {
      return true;
    }
    default: {
      return false;
    }
    }
  }

  static bool eqb(typename O::t x, typename O::t y) {
    return eq_dec(std::move(x), std::move(y));
  }
};

using Nat_as_OT = Nat;

template <OrderedType O> struct MakeListOrdering {
  using MO = OrderedTypeFacts<O>;
};

template <OrderedType X> struct MakeRaw {
  using MX = OrderedTypeFacts<X>;
  using ML = OrderedTypeLists<X>;
  using elt = typename X::t;
  using t = List<elt>;

  static const t &empty() {
    static const t v = List<typename X::t>::nil();
    return v;
  }

  static bool is_empty(const List<typename X::t> &l) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(l.v())) {
      return true;
    }
    return false;
  }

  static bool mem(typename X::t x, const List<typename X::t> &s) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return false;
    }
    const auto &[y, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    switch (X::compare(x, y)) {
    case Comparison::EQ: {
      return true;
    }
    case Comparison::LT: {
      return false;
    }
    case Comparison::GT: {
      return mem(std::move(x), *l);
    }
    default:
      std::unreachable();
    }
  }

  static List<typename X::t> add(typename X::t x,
                                 const List<typename X::t> &s) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return List<typename X::t>::cons(std::move(x),
                                       List<typename X::t>::nil());
    }
    const auto &[y, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    switch (X::compare(x, y)) {
    case Comparison::EQ: {
      return s;
    }
    case Comparison::LT: {
      return List<typename X::t>::cons(std::move(x), s);
    }
    case Comparison::GT: {
      return List<typename X::t>::cons(y, add(std::move(x), *l));
    }
    default:
      std::unreachable();
    }
  }

  static List<elt> singleton(typename X::t x) {
    return List<elt>::cons(std::move(x), List<elt>::nil());
  }

  static t remove(typename X::t x, const List<typename X::t> &s) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return List<typename X::t>::nil();
    }
    const auto &[y, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    switch (X::compare(x, y)) {
    case Comparison::EQ: {
      return *l;
    }
    case Comparison::LT: {
      return s;
    }
    case Comparison::GT: {
      return List<typename X::t>::cons(y, remove(std::move(x), *l));
    }
    default:
      std::unreachable();
    }
  }

  static t union_(List<typename X::t> s, t x) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return x;
    }
    const auto &[x0, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    auto union_aux_impl = [&](auto &_self_union_aux,
                              List<typename X::t> s_) -> List<typename X::t> {
      if (std::holds_alternative<typename List<typename X::t>::Nil>(s_.v())) {
        return s;
      }
      const auto &[x_, l_] =
          std::get<typename List<typename X::t>::Cons>(s_.v());
      switch (X::compare(x0, x_)) {
      case Comparison::EQ: {
        return List<typename X::t>::cons(x0, union_(*l, *l_));
      }
      case Comparison::LT: {
        return List<typename X::t>::cons(x0, union_(*l, s_));
      }
      case Comparison::GT: {
        return List<typename X::t>::cons(x_,
                                         _self_union_aux(_self_union_aux, *l_));
      }
      default:
        std::unreachable();
      }
    };
    auto union_aux = [&](List<typename X::t> s_) -> List<typename X::t> {
      return union_aux_impl(union_aux_impl, std::move(s_));
    };
    return union_aux(std::move(x));
  }

  static t inter(const List<typename X::t> &s, const t &x) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return List<typename X::t>::nil();
    }
    const auto &[x0, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    auto inter_aux = [&](const List<typename X::t> &s_) -> List<typename X::t> {
      const List<typename X::t> *cur_s_ = &s_;
      while (const auto *c =
                 std::get_if<typename List<typename X::t>::Cons>(&cur_s_->v())) {
        const auto &[x_, l_] = *c;
        switch (X::compare(x0, x_)) {
        case Comparison::EQ: {
          return List<typename X::t>::cons(x0, inter(*l, *l_));
        }
        case Comparison::LT: {
          return inter(*l, *cur_s_);
        }
        case Comparison::GT: {
          cur_s_ = l_.get();
          break;
        }
        default:
          std::unreachable();
        }
      }
      return List<typename X::t>::nil();
    };
    return inter_aux(x);
  }

  static t diff(List<typename X::t> s, const t &x) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return List<typename X::t>::nil();
    }
    const auto &[x0, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    auto diff_aux = [&](const List<typename X::t> &s_) -> List<typename X::t> {
      const List<typename X::t> *cur_s_ = &s_;
      while (const auto *c =
                 std::get_if<typename List<typename X::t>::Cons>(&cur_s_->v())) {
        const auto &[x_, l_] = *c;
        switch (X::compare(x0, x_)) {
        case Comparison::EQ: {
          return diff(*l, *l_);
        }
        case Comparison::LT: {
          return List<typename X::t>::cons(x0, diff(*l, *cur_s_));
        }
        case Comparison::GT: {
          cur_s_ = l_.get();
          break;
        }
        default:
          std::unreachable();
        }
      }
      return s;
    };
    return diff_aux(x);
  }

  static bool equal(const List<typename X::t> &s,
                    const List<typename X::t> &s_) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      if (std::holds_alternative<typename List<typename X::t>::Nil>(s_.v())) {
        return true;
      }
      return false;
    } else {
      const auto &[x, l] = std::get<typename List<typename X::t>::Cons>(s.v());
      if (std::holds_alternative<typename List<typename X::t>::Nil>(s_.v())) {
        return false;
      }
      const auto &[x_, l_] =
          std::get<typename List<typename X::t>::Cons>(s_.v());
      switch (X::compare(x, x_)) {
      case Comparison::EQ: {
        return equal(*l, *l_);
      }
      default: {
        return false;
      }
      }
    }
  }

  static bool subset(const List<typename X::t> &s,
                     const List<typename X::t> &s_) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return true;
    }
    const auto &[x, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s_.v())) {
      return false;
    }
    const auto &[x_, l_] = std::get<typename List<typename X::t>::Cons>(s_.v());
    switch (X::compare(x, x_)) {
    case Comparison::EQ: {
      return subset(*l, *l_);
    }
    case Comparison::LT: {
      return false;
    }
    case Comparison::GT: {
      return subset(s, *l_);
    }
    default:
      std::unreachable();
    }
  }

  template <typename T1, typename F>
  static T1 fold(F &&f, const List<typename X::t> &s, T1 i) {
    return s.template fold_left<T1>(
        [=](T1 _x0, elt _x1) -> T1 {
          return Basics::template flip<elt, T1, T1>(f, _x0, _x1);
        },
        std::move(i));
  }

  template <typename F> static t filter(F &&f, const List<typename X::t> &s) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return List<typename X::t>::nil();
    }
    const auto &[x, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    if (f(x)) {
      return List<typename X::t>::cons(x, filter(f, *l));
    }
    return filter(f, *l);
  }

  template <typename F>
  static bool for_all(F &&f, const List<typename X::t> &s) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return true;
    }
    const auto &[x, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    if (f(x)) {
      return for_all(f, *l);
    }
    return false;
  }

  template <typename F>
  static bool exists_(F &&f, const List<typename X::t> &s) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return false;
    }
    const auto &[x, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    if (f(x)) {
      return true;
    }
    return exists_(f, *l);
  }

  template <typename F>
  static std::pair<t, t> partition(F &&f, const List<typename X::t> &s) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return std::make_pair(List<typename X::t>::nil(),
                            List<typename X::t>::nil());
    }
    const auto &[x, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    auto [s1, s2] = partition(f, *l);
    return f(x)
        ? std::make_pair(List<typename X::t>::cons(x, std::move(s1)),
                         std::move(s2))
        : std::make_pair(std::move(s1),
                         List<typename X::t>::cons(x, std::move(s2)));
  }

  static uint64_t cardinal(const t &x) { return x.length(); }

  static List<elt> elements(List<typename X::t> x) { return x; }

  static std::optional<elt> min_elt(const List<typename X::t> &s) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return std::optional<elt>();
    }
    const auto &[x, _] = std::get<typename List<typename X::t>::Cons>(s.v());
    return std::make_optional<elt>(x);
  }

  static std::optional<elt> max_elt(const List<typename X::t> &s) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      return std::optional<elt>();
    }
    const auto &[x, l] = std::get<typename List<typename X::t>::Cons>(s.v());
    if (std::holds_alternative<typename List<typename X::t>::Nil>(l->v())) {
      return std::make_optional<elt>(x);
    }
    return max_elt(*l);
  }

  static std::optional<elt> choose(const t &x) { return min_elt(x); }

  static Comparison compare(const List<typename X::t> &s,
                            const List<typename X::t> &s_) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
      if (std::holds_alternative<typename List<typename X::t>::Nil>(s_.v())) {
        return Comparison::EQ;
      }
      return Comparison::LT;
    } else {
      const auto &[x, s0] = std::get<typename List<typename X::t>::Cons>(s.v());
      if (std::holds_alternative<typename List<typename X::t>::Nil>(s_.v())) {
        return Comparison::GT;
      }
      const auto &[x_, s_0] =
          std::get<typename List<typename X::t>::Cons>(s_.v());
      switch (X::compare(x, x_)) {
      case Comparison::EQ: {
        return compare(*s0, *s_0);
      }
      case Comparison::LT: {
        return Comparison::LT;
      }
      case Comparison::GT: {
        return Comparison::GT;
      }
      default:
        std::unreachable();
      }
    }
  }

  static bool inf(typename X::t x, const List<typename X::t> &l) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(l.v())) {
      return true;
    }
    const auto &[y, _] = std::get<typename List<typename X::t>::Cons>(l.v());
    switch (X::compare(std::move(x), y)) {
    case Comparison::LT: {
      return true;
    }
    default: {
      return false;
    }
    }
  }

  static bool isok(const List<typename X::t> &l) {
    if (std::holds_alternative<typename List<typename X::t>::Nil>(l.v())) {
      return true;
    }
    const auto &[x, l0] = std::get<typename List<typename X::t>::Cons>(l.v());
    return inf(x, *l0) && isok(*l0);
  }

  using L = MakeListOrdering<X>;
};

template <OrderedType X> struct Make {
  using Raw = MakeRaw<X>;

  struct E {
    using t = typename X::t;

    static Comparison compare(t x, t x0) {
      return X::compare(std::move(x), std::move(x0));
    }

    static bool eq_dec(t x, t x0) {
      return X::eq_dec(std::move(x), std::move(x0));
    }
  };

  using elt = typename X::t;

  struct t_ {
    typename Raw::t this_;
  };

  using t = t_;

  static bool mem(typename X::t x, const t_ &s) {
    return Raw::mem(std::move(x), s.this_);
  }

  static t add(typename X::t x, const t_ &s) {
    return t_{Raw::add(std::move(x), s.this_)};
  }

  static t remove(typename X::t x, const t_ &s) {
    return t_{Raw::remove(std::move(x), s.this_)};
  }

  static t singleton(typename X::t x) {
    return t_{Raw::singleton(std::move(x))};
  }

  static t union_(const t_ &s, const t_ &s_) {
    return t_{Raw::union_(s.this_, s_.this_)};
  }

  static t inter(const t_ &s, const t_ &s_) {
    return t_{Raw::inter(s.this_, s_.this_)};
  }

  static t diff(const t_ &s, const t_ &s_) {
    return t_{Raw::diff(s.this_, s_.this_)};
  }

  static bool equal(const t_ &s, const t_ &s_) {
    return Raw::equal(s.this_, s_.this_);
  }

  static bool subset(const t_ &s, const t_ &s_) {
    return Raw::subset(s.this_, s_.this_);
  }

  static const t &empty() {
    static const t v = t_{Raw::empty()};
    return v;
  }

  static bool is_empty(const t_ &s) { return Raw::is_empty(s.this_); }

  static List<elt> elements(const t_ &s) { return Raw::elements(s.this_); }

  static std::optional<elt> choose(const t_ &s) { return Raw::choose(s.this_); }

  template <typename T1, typename F>
  static T1 fold(F &&f, const t_ &s, const T1 &x) {
    return Raw::template fold<T1>(f, s.this_, x);
  }

  static uint64_t cardinal(const t_ &s) { return Raw::cardinal(s.this_); }

  template <typename F> static t filter(F &&f, const t_ &s) {
    return t_{Raw::filter(f, s.this_)};
  }

  template <typename F> static bool for_all(F &&f, const t_ &s) {
    return Raw::for_all(f, s.this_);
  }

  template <typename F> static bool exists_(F &&f, const t_ &s) {
    return Raw::exists_(f, s.this_);
  }

  template <typename F> static std::pair<t, t> partition(F &&f, const t_ &s) {
    std::pair<List<typename X::t>, List<typename X::t>> p =
        Raw::partition(f, s.this_);
    return std::make_pair(t_{std::move(p.first)}, t_{std::move(p.second)});
  }

  static bool eq_dec(const t_ &s0, const t_ &s_0) {
    const List<typename X::t> &this_0 = s0.this_;
    const List<typename X::t> &this_1 = s_0.this_;
    bool b = Raw::equal(this_0, this_1);
    return b;
  }

  static Comparison compare(const t_ &s, const t_ &s_) {
    return Raw::compare(s.this_, s_.this_);
  }

  static std::optional<elt> min_elt(const t_ &s) {
    return Raw::min_elt(s.this_);
  }

  static std::optional<elt> max_elt(const t_ &s) {
    return Raw::max_elt(s.this_);
  }
};

struct NatModuleMissingMembers {
  using FunSet = Make<Nat_as_OT>;
  /// Creates a set, places one nat in it, then checks if the set contains the
  /// nat.
  static bool test_set(uint64_t n);
};

template <typename A>
CompSpecT<A> Datatypes::CompSpec2Type(const A &, const A &, Comparison x) {
  return CompareSpec2Type(x);
}

template <typename A, typename B, typename C, typename F>
  requires std::is_invocable_r_v<C, F &, const A &, const B &>
C Basics::flip(F &&f, const B &x, const A &y) {
  return f(y, x);
}
