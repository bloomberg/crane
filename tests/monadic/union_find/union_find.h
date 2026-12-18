#pragma once
/// @file
/// Union-find (disjoint sets over <tt>0 \.\. n - 1</tt>), twice.
///
/// Both versions keep a forest in which every element points to a parent and
/// roots point to themselves; each node also carries a rank. `find` follows
/// parent links to the root and then points every visited node straight at it
/// (path compression); `union` links the root of smaller rank under the root of
/// larger rank, bumping the rank on a tie (union by rank).
///
/// - `find_ST`, `union_ST`, `same_ST` work in place on an ST array of
/// `(parent, rank)` nodes, extracted to a `std::vector`; each is a C++ function
/// of its own taking the array. A read or write is O(1), so a sequence of `m`
/// operations on `n` elements costs O(m α(n)), α the inverse Ackermann
/// function, plus O(n) for `make_ST`.
/// - `find_fun`, `union_fun`, `same_fun` are the same algorithm on a persistent
/// AVL map (`FMapAVL`) from elements to nodes, where a missing element is a
/// root of rank 0, so `empty_uf` is the initial partition. A lookup or update
/// costs O(log n), so operations cost O(α(n) log n) amortized when the
/// structure is used linearly, and O(log² n) each in the worst case (union by
/// rank alone bounds paths by log n).
///
/// `find` recurses on a fuel argument, which is always the element count `n`.
/// Fuel never runs out: parent links are acyclic and stay within
/// <tt>0 \.\. n - 1</tt>, so a path to a root visits fewer than `n` nodes
/// (`find_fun_root` in `UnionFindProofs`). The fuel is decremented once per
/// step, so it does not change the complexity.
///
/// `UnionFindProofs` shows that `union_find_ST` computes `union_find_fun`.

#include "saturating.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
#include <concepts>
#include <crane_fn.h>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <numeric>
#include <optional>
#include <span>
#include <stdexcept>
#include <string>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

enum class Reflect;
template <typename A> struct List;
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

struct ListDef {
  /// `seq` computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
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

  List<A> rev1() const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_rev1 {
      A x;
    };

    using _frame = std::variant<_call, _after_rev1>;
    List<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = List<A>::nil();
        } else {
          const auto &[x, l_] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_rev1{x});
          _stack.emplace_back(_call{l_.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_rev1>(_popped));
        _stack.pop_back();
        _result = _result.app(List<A>::cons(std::move(x), List<A>::nil()));
      }
    }
    return _result;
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

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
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
template <typename el> struct node;
struct Op;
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

template <OrderedType O> struct OrderedTypeLists {};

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
  static uint64_t bitwise(F &&op0, uint64_t n, uint64_t a, uint64_t b) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t b;
      uint64_t a;
      uint64_t n;
    };

    struct _after_bitwise {
      uint64_t a;
      uint64_t b;
    };

    using _frame = std::variant<_call, _after_bitwise>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{b, a, n});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [b, a, n] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (n == 0) {
          _result = 0;
        } else {
          uint64_t n_ = n - 1;
          _stack.emplace_back(_after_bitwise{a, b});
          _stack.emplace_back(_call{div2(b), div2(a), n_});
        }
      } else {
        auto [a, b] = std::move(std::get<_after_bitwise>(_popped));
        _stack.pop_back();
        _result =
            (op0(odd(a), odd(b)) ? UINT64_C(1) : UINT64_C(0)) + 2 * _result;
      }
    }
    return _result;
  }

  static uint64_t land(uint64_t a, uint64_t b);
  static uint64_t lor(uint64_t a, uint64_t b);
  static uint64_t ldiff(uint64_t a, uint64_t b);
  static uint64_t lxor(uint64_t a, uint64_t b);
  using NumberNotations = NumberNotations;

  /// Recursion function.
  ///
  /// @tparam F callable for parameter @p s
  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, uint64_t &, A &&>
  static A recursion(A x, F &&s, uint64_t n) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t n;
    };

    struct _after_recursion {
      uint64_t n0;
    };

    using _frame = std::variant<_call, _after_recursion>;
    A _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{n});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [n] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (n == 0) {
          _result = std::move(x);
        } else {
          uint64_t n0 = n - 1;
          _stack.emplace_back(_after_recursion{n0});
          _stack.emplace_back(_call{n0});
        }
      } else {
        auto [n0] = std::move(std::get<_after_recursion>(_popped));
        _stack.pop_back();
        _result = s(n0, std::move(_result));
      }
    }
    return _result;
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
    requires std::is_invocable_r_v<A, F &, A &> &&
             std::is_invocable_r_v<P, G &, uint64_t &, A, P &&>
  static P iter_rect(F &&f, A a, P h0, G &&hS, uint64_t n) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t n;
    };

    struct _after_iter_rect {
      uint64_t n0;
    };

    using _frame = std::variant<_call, _after_iter_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{n});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [n] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (n == 0) {
          _result = h0;
        } else {
          uint64_t n0 = n - 1;
          _stack.emplace_back(_after_iter_rect{n0});
          _stack.emplace_back(_call{n0});
        }
      } else {
        auto [n0] = std::move(std::get<_after_iter_rect>(_popped));
        _stack.pop_back();
        _result = hS(
            n0,
            [&]() {
              auto f0 = [&](uint64_t n1) -> A {
                // _stack holds the calls still to run and the work left after
                // each.
                struct _call {
                  uint64_t n1;
                };

                struct _after_f0 {};

                using _frame = std::variant<_call, _after_f0>;
                A _result{};
                crane::small_vector<_frame> _stack;
                _stack.emplace_back(_call{n1});
                while (!_stack.empty()) {
                  _frame &_popped = _stack.back();
                  if (std::holds_alternative<_call>(_popped)) {
                    auto [n1] = std::move(std::get<_call>(_popped));
                    _stack.pop_back();
                    if (n1 == 0) {
                      _result = a;
                    } else {
                      uint64_t n2 = n1 - 1;
                      _stack.emplace_back(_after_f0{});
                      _stack.emplace_back(_call{n2});
                    }
                  } else {
                    _stack.pop_back();
                    _result = f(_result);
                  }
                }
                return _result;
              };
              return f0(n0);
            }(),
            std::move(_result));
      }
    }
    return _result;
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
    requires std::is_invocable_r_v<Q, G &, uint64_t &, uint64_t &, P &&>
  static P OddT_EvenT_rect(F &&hQP, const Q &hQ0, G &&hPQ, uint64_t n0,
                           uint64_t h) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t h;
      uint64_t n0;
    };

    struct _after_OddT_EvenT_rect {
      uint64_t n1;
      uint64_t hES;
      uint64_t hO;
    };

    using _frame = std::variant<_call, _after_OddT_EvenT_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{h, n0});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [h, n0] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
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
          _result = hQP(UINT64_C(0), EvenT_0, hQ0);
        } else {
          uint64_t n1 = n - 1;
          uint64_t hES = OddT_S_EvenT(n1 + 1, h);
          uint64_t hO = EvenT_S_OddT(n1, hES);
          _stack.emplace_back(_after_OddT_EvenT_rect{n1, hES, hO});
          _stack.emplace_back(_call{hO, n1});
        }
      } else {
        auto [n1, hES, hO] =
            std::move(std::get<_after_OddT_EvenT_rect>(_popped));
        _stack.pop_back();
        _result = hQP(n1 + 1, hES, hPQ(n1, hO, std::move(_result)));
      }
    }
    return _result;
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
    const List<typename X::t> *cur_s = &s;
    while (const auto *c =
               std::get_if<typename List<typename X::t>::Cons>(&cur_s->v())) {
      const auto &[y, l] = *c;
      switch (X::compare(x, y)) {
      case Comparison::EQ: {
        return true;
      }
      case Comparison::LT: {
        return false;
      }
      case Comparison::GT: {
        cur_s = l.get();
        break;
      }
      default:
        std::unreachable();
      }
    }
    return false;
  }

  static List<typename X::t> add(typename X::t x,
                                 const List<typename X::t> &s) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<typename X::t>> _root{};
    std::shared_ptr<List<typename X::t>> *_write = nullptr;
    const List<typename X::t> *cur_s = &s;
    while (const auto *c =
               std::get_if<typename List<typename X::t>::Cons>(&cur_s->v())) {
      const auto &[y, l] = *c;
      switch (X::compare(x, y)) {
      case Comparison::EQ: {
        auto _value = *cur_s;
        (_write ? *(*_write = std::make_shared<List<typename X::t>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        return std::move(*_root);
      }
      case Comparison::LT: {
        auto _value =
            List<typename X::t>::cons(std::move(x), crane::shared_child(cur_s));
        (_write ? *(*_write = std::make_shared<List<typename X::t>>(
                        std::move(_value)))
                : _root.emplace(std::move(_value)));
        return std::move(*_root);
      }
      case Comparison::GT: {
        auto _cell = typename List<typename X::t>::Cons(y, nullptr);
        List<typename X::t> &_node =
            _write ? *(*_write = std::make_shared<List<typename X::t>>(
                           std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<typename X::t>::Cons>(_node.v_mut()).l;
        cur_s = l.get();
        continue;
        break;
      }
      default:
        std::unreachable();
      }
    }
    auto _value =
        List<typename X::t>::cons(std::move(x), List<typename X::t>::nil());
    (_write ? *(*_write =
                    std::make_shared<List<typename X::t>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  static List<elt> singleton(typename X::t x) {
    return List<elt>::cons(std::move(x), List<elt>::nil());
  }

  static t remove(typename X::t x, const List<typename X::t> &s) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<t> _root{};
    std::shared_ptr<t> *_write = nullptr;
    const List<typename X::t> *cur_s = &s;
    while (const auto *c =
               std::get_if<typename List<typename X::t>::Cons>(&cur_s->v())) {
      const auto &[y, l] = *c;
      switch (X::compare(x, y)) {
      case Comparison::EQ: {
        auto _value = *l;
        (_write ? *(*_write = std::make_shared<t>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        return std::move(*_root);
      }
      case Comparison::LT: {
        auto _value = *cur_s;
        (_write ? *(*_write = std::make_shared<t>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        return std::move(*_root);
      }
      case Comparison::GT: {
        auto _cell = typename List<typename X::t>::Cons(y, nullptr);
        t &_node = _write ? *(*_write = std::make_shared<t>(std::move(_cell)))
                          : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<typename X::t>::Cons>(_node.v_mut()).l;
        cur_s = l.get();
        continue;
        break;
      }
      default:
        std::unreachable();
      }
    }
    auto _value = List<typename X::t>::nil();
    (_write ? *(*_write = std::make_shared<t>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  static t union_(List<typename X::t> s, t x) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      t x;
      List<typename X::t> s;
    };

    struct _call_union_aux {
      List<typename X::t> s_;
      std::shared_ptr<List<typename X::t>> l;
      List<typename X::t> s;
      typename X::t x0;
    };

    struct _after_union {
      typename X::t x0;
    };

    struct _after_union_in_Cons {
      typename X::t x0;
    };

    struct _after_union_aux {
      typename X::t x_;
    };

    using _frame = std::variant<_call, _call_union_aux, _after_union,
                                _after_union_in_Cons, _after_union_aux>;
    t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{std::move(x), std::move(s)});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [x, s] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
          _result = std::move(x);
        } else {
          const auto &[x0, l] =
              std::get<typename List<typename X::t>::Cons>(s.v());
          _stack.emplace_back(_call_union_aux{std::move(x), l, s, x0});
        }
      } else if (std::holds_alternative<_call_union_aux>(_popped)) {
        auto [s_, l, s, x0] = std::move(std::get<_call_union_aux>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<typename List<typename X::t>::Nil>(s_.v())) {
          _result = std::move(s);
        } else {
          const auto &[x_, l_] =
              std::get<typename List<typename X::t>::Cons>(s_.v());
          switch (X::compare(x0, x_)) {
          case Comparison::EQ: {
            _stack.emplace_back(_after_union{std::move(x0)});
            _stack.emplace_back(_call{*l_, *l});
            break;
          }
          case Comparison::LT: {
            _stack.emplace_back(_after_union_in_Cons{std::move(x0)});
            _stack.emplace_back(_call{std::move(s_), *l});
            break;
          }
          case Comparison::GT: {
            _stack.emplace_back(_after_union_aux{x_});
            _stack.emplace_back(
                _call_union_aux{*l_, std::move(l), std::move(s),
                                std::move(x0)});
            break;
          }
          default:
            std::unreachable();
          }
        }
      } else if (std::holds_alternative<_after_union>(_popped)) {
        auto [x0] = std::move(std::get<_after_union>(_popped));
        _stack.pop_back();
        _result = List<typename X::t>::cons(x0, std::move(_result));
      } else if (std::holds_alternative<_after_union_in_Cons>(_popped)) {
        auto [x0] = std::move(std::get<_after_union_in_Cons>(_popped));
        _stack.pop_back();
        _result = List<typename X::t>::cons(x0, std::move(_result));
      } else {
        auto [x_] = std::move(std::get<_after_union_aux>(_popped));
        _stack.pop_back();
        _result = List<typename X::t>::cons(std::move(x_), std::move(_result));
      }
    }
    return _result;
  }

  static t inter(const List<typename X::t> &s, const t &x) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const t *x;
      const List<typename X::t> *s;
    };

    struct _call_inter_aux {
      const List<typename X::t> *s_;
      std::shared_ptr<List<typename X::t>> l;
      typename X::t x0;
    };

    struct _after_inter {
      typename X::t x0;
    };

    using _frame = std::variant<_call, _call_inter_aux, _after_inter>;
    t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&x, &s});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const t &x = *std::get<_call>(_popped).x;
        const List<typename X::t> &s = *std::get<_call>(_popped).s;
        _stack.pop_back();
        if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
          _result = List<typename X::t>::nil();
        } else {
          const auto &[x0, l] =
              std::get<typename List<typename X::t>::Cons>(s.v());
          _stack.emplace_back(_call_inter_aux{&x, l, x0});
        }
      } else if (std::holds_alternative<_call_inter_aux>(_popped)) {
        const List<typename X::t> &s_ = *std::get<_call_inter_aux>(_popped).s_;
        auto [_, l, x0] = std::move(std::get<_call_inter_aux>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<typename List<typename X::t>::Nil>(s_.v())) {
          _result = List<typename X::t>::nil();
        } else {
          const auto &[x_, l_] =
              std::get<typename List<typename X::t>::Cons>(s_.v());
          switch (X::compare(x0, x_)) {
          case Comparison::EQ: {
            _stack.emplace_back(_after_inter{std::move(x0)});
            _stack.emplace_back(_call{l_.get(), crane_raw(l)});
            break;
          }
          case Comparison::LT: {
            _stack.emplace_back(_call{&s_, crane_raw(l)});
            break;
          }
          case Comparison::GT: {
            _stack.emplace_back(
                _call_inter_aux{l_.get(), std::move(l), std::move(x0)});
            break;
          }
          default:
            std::unreachable();
          }
        }
      } else {
        auto [x0] = std::move(std::get<_after_inter>(_popped));
        _stack.pop_back();
        _result = List<typename X::t>::cons(x0, std::move(_result));
      }
    }
    return _result;
  }

  static t diff(List<typename X::t> s, const t &x) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const t *x;
      List<typename X::t> s;
    };

    struct _call_diff_aux {
      const List<typename X::t> *s_;
      std::shared_ptr<List<typename X::t>> l;
      List<typename X::t> s;
      typename X::t x0;
    };

    struct _after_diff {
      typename X::t x0;
    };

    using _frame = std::variant<_call, _call_diff_aux, _after_diff>;
    t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&x, std::move(s)});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const t &x = *std::get<_call>(_popped).x;
        auto [_, s] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
          _result = List<typename X::t>::nil();
        } else {
          const auto &[x0, l] =
              std::get<typename List<typename X::t>::Cons>(s.v());
          _stack.emplace_back(_call_diff_aux{&x, l, s, x0});
        }
      } else if (std::holds_alternative<_call_diff_aux>(_popped)) {
        const List<typename X::t> &s_ = *std::get<_call_diff_aux>(_popped).s_;
        auto [_, l, s, x0] = std::move(std::get<_call_diff_aux>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<typename List<typename X::t>::Nil>(s_.v())) {
          _result = std::move(s);
        } else {
          const auto &[x_, l_] =
              std::get<typename List<typename X::t>::Cons>(s_.v());
          switch (X::compare(x0, x_)) {
          case Comparison::EQ: {
            _stack.emplace_back(_call{l_.get(), *l});
            break;
          }
          case Comparison::LT: {
            _stack.emplace_back(_after_diff{std::move(x0)});
            _stack.emplace_back(_call{&s_, *l});
            break;
          }
          case Comparison::GT: {
            _stack.emplace_back(_call_diff_aux{l_.get(), std::move(l),
                                               std::move(s), std::move(x0)});
            break;
          }
          default:
            std::unreachable();
          }
        }
      } else {
        auto [x0] = std::move(std::get<_after_diff>(_popped));
        _stack.pop_back();
        _result = List<typename X::t>::cons(x0, std::move(_result));
      }
    }
    return _result;
  }

  static bool equal(const List<typename X::t> &s,
                    const List<typename X::t> &s_) {
    const List<typename X::t> *cur_s_ = &s_;
    const List<typename X::t> *cur_s = &s;
    while (const auto *c =
               std::get_if<typename List<typename X::t>::Cons>(&cur_s->v())) {
      const auto &[x, l] = *c;
      if (std::holds_alternative<typename List<typename X::t>::Nil>(cur_s_->v())) {
        return false;
      }
      const auto &[x_, l_] =
          std::get<typename List<typename X::t>::Cons>(cur_s_->v());
      switch (X::compare(x, x_)) {
      case Comparison::EQ: {
        cur_s_ = l_.get();
        cur_s = l.get();
        break;
      }
      default: {
        return false;
      }
      }
    }
    if (std::holds_alternative<typename List<typename X::t>::Nil>(cur_s_->v())) {
      return true;
    }
    return false;
  }

  static bool subset(const List<typename X::t> &s,
                     const List<typename X::t> &s_) {
    const List<typename X::t> *cur_s_ = &s_;
    const List<typename X::t> *cur_s = &s;
    while (const auto *c =
               std::get_if<typename List<typename X::t>::Cons>(&cur_s->v())) {
      const auto &[x, l] = *c;
      if (std::holds_alternative<typename List<typename X::t>::Nil>(cur_s_->v())) {
        return false;
      }
      const auto &[x_, l_] =
          std::get<typename List<typename X::t>::Cons>(cur_s_->v());
      switch (X::compare(x, x_)) {
      case Comparison::EQ: {
        cur_s_ = l_.get();
        cur_s = l.get();
        break;
      }
      case Comparison::LT: {
        return false;
      }
      case Comparison::GT: {
        cur_s_ = l_.get();
        break;
      }
      default:
        std::unreachable();
      }
    }
    return true;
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
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<t> _root{};
    std::shared_ptr<t> *_write = nullptr;
    const List<typename X::t> *cur_s = &s;
    while (const auto *c =
               std::get_if<typename List<typename X::t>::Cons>(&cur_s->v())) {
      const auto &[x, l] = *c;
      if (f(x)) {
        auto _cell = typename List<typename X::t>::Cons(x, nullptr);
        t &_node = _write ? *(*_write = std::make_shared<t>(std::move(_cell)))
                          : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<typename X::t>::Cons>(_node.v_mut()).l;
      }
      cur_s = l.get();
    }
    auto _value = List<typename X::t>::nil();
    (_write ? *(*_write = std::make_shared<t>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  template <typename F>
  static bool for_all(F &&f, const List<typename X::t> &s) {
    const List<typename X::t> *cur_s = &s;
    while (const auto *c =
               std::get_if<typename List<typename X::t>::Cons>(&cur_s->v())) {
      const auto &[x, l] = *c;
      if (f(x)) {
        cur_s = l.get();
      } else {
        return false;
      }
    }
    return true;
  }

  template <typename F>
  static bool exists_(F &&f, const List<typename X::t> &s) {
    const List<typename X::t> *cur_s = &s;
    while (const auto *c =
               std::get_if<typename List<typename X::t>::Cons>(&cur_s->v())) {
      const auto &[x, l] = *c;
      if (f(x)) {
        return true;
      }
      cur_s = l.get();
    }
    return false;
  }

  template <typename F>
  static std::pair<t, t> partition(F &&f, const List<typename X::t> &s) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<typename X::t> *s;
    };

    struct _after_partition {
      typename X::t x;
    };

    using _frame = std::variant<_call, _after_partition>;
    std::pair<t, t> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&s});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<typename X::t> &s = *std::get<_call>(_popped).s;
        _stack.pop_back();
        if (std::holds_alternative<typename List<typename X::t>::Nil>(s.v())) {
          _result = std::make_pair(List<typename X::t>::nil(),
                                   List<typename X::t>::nil());
        } else {
          const auto &[x, l] =
              std::get<typename List<typename X::t>::Cons>(s.v());
          _stack.emplace_back(_after_partition{x});
          _stack.emplace_back(_call{l.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_partition>(_popped));
        _stack.pop_back();
        auto [s1, s2] = std::move(_result);
        if (f(x)) {
          _result = std::make_pair(
              List<typename X::t>::cons(std::move(x), std::move(s1)),
              std::move(s2));
        } else {
          _result =
              std::make_pair(std::move(s1), List<typename X::t>::cons(
                                                std::move(x), std::move(s2)));
        }
      }
    }
    return _result;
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
    const List<typename X::t> *cur_s = &s;
    while (const auto *c =
               std::get_if<typename List<typename X::t>::Cons>(&cur_s->v())) {
      const auto &[x, l] = *c;
      if (std::holds_alternative<typename List<typename X::t>::Nil>(l->v())) {
        return std::make_optional<elt>(x);
      }
      cur_s = l.get();
    }
    return std::optional<elt>();
  }

  static std::optional<elt> choose(const t &x) { return min_elt(x); }

  static Comparison compare(const List<typename X::t> &s,
                            const List<typename X::t> &s_) {
    const List<typename X::t> *cur_s_ = &s_;
    const List<typename X::t> *cur_s = &s;
    while (const auto *c =
               std::get_if<typename List<typename X::t>::Cons>(&cur_s->v())) {
      const auto &[x, s0] = *c;
      if (std::holds_alternative<typename List<typename X::t>::Nil>(cur_s_->v())) {
        return Comparison::GT;
      }
      const auto &[x_, s_0] =
          std::get<typename List<typename X::t>::Cons>(cur_s_->v());
      switch (X::compare(x, x_)) {
      case Comparison::EQ: {
        cur_s_ = s_0.get();
        cur_s = s0.get();
        break;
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
    if (std::holds_alternative<typename List<typename X::t>::Nil>(cur_s_->v())) {
      return Comparison::EQ;
    }
    return Comparison::LT;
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
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<typename X::t> *l;
    };

    struct _after_isok {
      typename X::t x;
      std::shared_ptr<List<typename X::t>> l0;
    };

    using _frame = std::variant<_call, _after_isok>;
    bool _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<typename X::t> &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<typename List<typename X::t>::Nil>(l.v())) {
          _result = true;
        } else {
          const auto &[x, l0] =
              std::get<typename List<typename X::t>::Cons>(l.v());
          _stack.emplace_back(_after_isok{x, l0});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [x, l0] = std::move(std::get<_after_isok>(_popped));
        _stack.pop_back();
        _result = inf(std::move(x), *l0) && _result;
      }
    }
    return _result;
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

/// A node of the forest: its parent, rank, and data.
template <typename el> struct node {
  uint64_t parent;
  uint64_t rank;
  el data;

  // ACCESSORS
  template <typename U> operator node<U>() const {
    return {parent, rank, [&]() -> U {
      if constexpr (crane_convertible<U, const el &>) {
        return crane_convert<U>(data);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }
};

/// A batch of operations: `Union x y` merges the sets of `x` and `y`,
/// `Same x y` asks whether they are in the same set.
struct Op {
  // TYPES
  struct Union {
    uint64_t x;
    uint64_t y;
  };

  struct Same {
    uint64_t x;
    uint64_t y;
  };

  using variant_t = std::variant<Union, Same>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Op() {}

  explicit Op(Union _v) : v_(std::move(_v)) {}

  explicit Op(Same _v) : v_(std::move(_v)) {}

  static Op Union_(uint64_t x, uint64_t y) { return Op(Union{x, y}); }

  static Op same(uint64_t x, uint64_t y) { return Op(Same{x, y}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

using T = uint64_t;
void init_ST(std::span<node<uint64_t>> a, const List<uint64_t> &elems,
             uint64_t n, uint64_t i);
/// `Acc_intro_generator` puts `2^10` layers of `Acc_intro` in front of `lt_wf`,
/// so that `make_ST` also computes in Rocq.
std::shared_ptr<std::vector<node<T>>> make_ST(uint64_t n, uint64_t def,
                                              const List<uint64_t> &elems);
uint64_t find_ST(std::span<node<uint64_t>> a, uint64_t fuel, uint64_t x);
void union_ST(uint64_t n, std::span<node<uint64_t>> a, uint64_t x, uint64_t y);
bool same_ST(uint64_t n, std::span<node<uint64_t>> a, uint64_t x, uint64_t y);
List<bool> run_ST(uint64_t n, std::span<node<uint64_t>> a, const List<Op> &ops);
/// Answers to the `Same` queries of @p ops, on @p n elements.
List<bool> union_find_ST_fuel(uint64_t n, const List<Op> &ops);
uint64_t find_ST_rec(const std::shared_ptr<std::vector<node<uint64_t>>> &a,
                     uint64_t x);
void union_ST_rec(const std::shared_ptr<std::vector<node<uint64_t>>> &a,
                  uint64_t x, uint64_t y);
bool same_ST_rec(const std::shared_ptr<std::vector<node<uint64_t>>> &a,
                 uint64_t x, uint64_t y);
List<bool> run_ST_rec(const std::shared_ptr<std::vector<node<uint64_t>>> &a,
                      const List<Op> &ops);
List<bool> union_find_ST_rec(uint64_t n, const List<Op> &ops);
using FunSet = Make<Nat_as_OT>;
using FunForest = Make<FunSet>;
using L = FunSet::t;
using Forest = FunForest::t;
L mk_set(uint64_t init);
std::optional<L> find_fun(const FunForest::t_ &f, uint64_t el);
std::optional<Forest> union_fun(const FunForest::t_ &f, uint64_t x, uint64_t y);
bool same_fun(const FunForest::t_ &f, uint64_t el1, uint64_t el2);
Forest init_elems(uint64_t num_elems, FunForest::t_ elems);
std::optional<std::pair<List<bool>, Forest>>
run_fun(const List<Op> &ops, const List<bool> &test_list,
        const FunForest::t_ &f);

struct UnionFind {
  /// The ST side is extracted one function per operation: `find_ST`,
  /// `union_ST`, `same_ST` and `run_ST` take the array, a
  /// `std::shared_ptr<std::vector<node>>`, by const reference, and write its
  /// elements through it.
  static List<bool> union_find_ST_fuel(uint64_t n, const List<Op> &ops);
  static List<bool> union_find_ST_rec(uint64_t n, const List<Op> &ops);
  static List<bool> union_find_fun(uint64_t num_elems, const List<Op> &ops);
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
