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
/// - find_ST, union_ST, same_ST work in place on an ST array of
/// `(parent, rank)` nodes, extracted to a `std::vector`; each is a C++ function
/// of its own taking the array. A read or write is O(1), so a sequence of `m`
/// operations on `n` elements costs O(m α(n)), α the inverse Ackermann
/// function, plus O(n) for make_ST.
/// - find_fun, union_fun, same_fun are the same algorithm on a persistent AVL
/// map (`FMapAVL`) from elements to nodes, where a missing element is a root of
/// rank 0, so empty_uf is the initial partition. A lookup or update costs O(log
/// n), so operations cost O(α(n) log n) amortized when the structure is used
/// linearly, and O(log² n) each in the worst case (union by rank alone bounds
/// paths by log n).
///
/// `find` recurses on a fuel argument, which is always the element count `n`.
/// Fuel never runs out: parent links are acyclic and stay within
/// <tt>0 \.\. n - 1</tt>, so a path to a root visits fewer than `n` nodes
/// (`find_fun_root` in `UnionFindProofs`). The fuel is decremented once per
/// step, so it does not change the complexity.
///
/// `UnionFindProofs` shows that union_find_ST computes union_find_fun.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <span>
#include <type_traits>
#include <utility>
#include <variant>
#include <vector>

enum class Comparison;

struct Datatypes {
  static Comparison CompOpp(Comparison r);
};

struct Positive;

/// Every definitions and early properties about positive numbers are placed in
/// a module `Pos` for qualification purpose.
struct Coq_Pos {
  static bool eq_dec(const Positive &p, const Positive &x0);
};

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
struct Z;
template <typename X> struct Compare;
struct Op;
template <typename M>
concept EqLtLe = requires {
  typename M::t;
};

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

template <EqLtLe O, typename P> struct MakeOrderTac {};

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
    // Tail recursion as a loop.
    const List<std::pair<typename X::t, T1>> *cur_s = &s;
    while (true) {
      if (std::holds_alternative<
              typename List<std::pair<typename X::t, T1>>::Nil>(cur_s->v())) {
        return false;
      } else {
        const auto &[p, l] =
            std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                cur_s->v());
        const auto &[k_, _] = p;
        auto &&_sv = X::compare(k, k_);
        if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
          return false;
        } else if (std::holds_alternative<typename Compare<typename X::t>::EQ>(
                       _sv.v())) {
          return true;
        } else {
          cur_s = l.get();
        }
      }
    }
  }

  template <typename T1>
  static std::optional<T1> find(typename X::t k,
                                const List<std::pair<typename X::t, T1>> &s) {
    // Tail recursion as a loop.
    const List<std::pair<typename X::t, T1>> *cur_s = &s;
    while (true) {
      if (std::holds_alternative<
              typename List<std::pair<typename X::t, T1>>::Nil>(cur_s->v())) {
        return std::optional<T1>();
      } else {
        const auto &[p, s_] =
            std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                cur_s->v());
        const auto &[k_, x] = p;
        auto &&_sv = X::compare(k, k_);
        if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
          return std::optional<T1>();
        } else if (std::holds_alternative<typename Compare<typename X::t>::EQ>(
                       _sv.v())) {
          return std::make_optional<T1>(x);
        } else {
          cur_s = s_.get();
        }
      }
    }
  }

  template <typename T1>
  static t<T1> add(typename X::t k, const T1 &x,
                   const List<std::pair<typename X::t, T1>> &s) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<t<T1>> _root{};
    std::shared_ptr<t<T1>> *_write = nullptr;
    const List<std::pair<typename X::t, T1>> *cur_s = &s;
    while (true) {
      if (std::holds_alternative<
              typename List<std::pair<typename X::t, T1>>::Nil>(cur_s->v())) {
        auto _value = List<std::pair<typename X::t, T1>>::cons(
            std::make_pair(std::move(k), x),
            List<std::pair<typename X::t, T1>>::nil());
        (_write ? *(*_write = std::make_shared<t<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[p, l] =
            std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                cur_s->v());
        const auto &[k_, y] = p;
        auto &&_sv = X::compare(k, k_);
        if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
          auto _value = List<std::pair<typename X::t, T1>>::cons(
              std::make_pair(std::move(k), x), crane::shared_child(cur_s));
          (_write ? *(*_write = std::make_shared<t<T1>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else if (std::holds_alternative<typename Compare<typename X::t>::EQ>(
                       _sv.v())) {
          auto _value = List<std::pair<typename X::t, T1>>::cons(
              std::make_pair(std::move(k), x), crane::shared_child(l));
          (_write ? *(*_write = std::make_shared<t<T1>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          auto _cell = typename List<std::pair<typename X::t, T1>>::Cons(
              std::make_pair(k_, y), nullptr);
          t<T1> &_node =
              _write ? *(*_write = std::make_shared<t<T1>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write =
              &std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                  _node.v_mut())
                  .l;
          cur_s = l.get();
          continue;
        }
      }
    }
    return std::move(*_root);
  }

  template <typename T1>
  static t<T1> remove(typename X::t k,
                      const List<std::pair<typename X::t, T1>> &s) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<t<T1>> _root{};
    std::shared_ptr<t<T1>> *_write = nullptr;
    const List<std::pair<typename X::t, T1>> *cur_s = &s;
    while (true) {
      if (std::holds_alternative<
              typename List<std::pair<typename X::t, T1>>::Nil>(cur_s->v())) {
        auto _value = List<std::pair<typename X::t, T1>>::nil();
        (_write ? *(*_write = std::make_shared<t<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[p, l] =
            std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                cur_s->v());
        const auto &[k_, x] = p;
        auto &&_sv = X::compare(k, k_);
        if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
          auto _value = *cur_s;
          (_write ? *(*_write = std::make_shared<t<T1>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else if (std::holds_alternative<typename Compare<typename X::t>::EQ>(
                       _sv.v())) {
          auto _value = *l;
          (_write ? *(*_write = std::make_shared<t<T1>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          auto _cell = typename List<std::pair<typename X::t, T1>>::Cons(
              std::make_pair(k_, x), nullptr);
          t<T1> &_node =
              _write ? *(*_write = std::make_shared<t<T1>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write =
              &std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                  _node.v_mut())
                  .l;
          cur_s = l.get();
          continue;
        }
      }
    }
    return std::move(*_root);
  }

  template <typename T1>
  static t<T1> elements(List<std::pair<typename X::t, T1>> m) {
    return m;
  }

  template <typename T1, typename T2, typename F0>
  static T2 fold(F0 &&f, const List<std::pair<typename X::t, T1>> &m, T2 acc) {
    // Tail recursion as a loop.
    T2 cur_acc = std::move(acc);
    const List<std::pair<typename X::t, T1>> *cur_m = &m;
    while (true) {
      if (std::holds_alternative<
              typename List<std::pair<typename X::t, T1>>::Nil>(cur_m->v())) {
        return cur_acc;
      } else {
        const auto &[p, m_] =
            std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                cur_m->v());
        const auto &[k, e] = p;
        cur_acc = f(k, e, std::move(cur_acc));
        cur_m = m_.get();
      }
    }
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<bool, F0 &, T1 &, T1 &>
  static bool equal(F0 &&cmp, const List<std::pair<typename X::t, T1>> &m,
                    const List<std::pair<typename X::t, T1>> &m_) {
    // Explicit stack for the non-tail recursion of equal.
    struct _call {
      const List<std::pair<typename X::t, T1>> *m_;
      const List<std::pair<typename X::t, T1>> *m;
    };

    struct _after_equal {
      T1 e;
      T1 e_;
    };

    using _frame = std::variant<_call, _after_equal>;
    bool _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m_, &m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr_, m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<std::pair<typename X::t, T1>> &m_ = *m_ptr_;
        const List<std::pair<typename X::t, T1>> &m = *m_ptr;
        if (std::holds_alternative<
                typename List<std::pair<typename X::t, T1>>::Nil>(m.v())) {
          if (std::holds_alternative<
                  typename List<std::pair<typename X::t, T1>>::Nil>(m_.v())) {
            _result = true;
          } else {
            _result = false;
          }
        } else {
          const auto &[p, l] = std::get<
              typename List<std::pair<typename X::t, T1>>::Cons>(m.v());
          const auto &[x, e] = p;
          if (std::holds_alternative<
                  typename List<std::pair<typename X::t, T1>>::Nil>(m_.v())) {
            _result = false;
          } else {
            const auto &[p0, l_] =
                std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                    m_.v());
            const auto &[x_, e_] = p0;
            auto &&_sv = X::compare(x, x_);
            if (std::holds_alternative<typename Compare<typename X::t>::EQ>(
                    _sv.v())) {
              _stack.emplace_back(_after_equal{e, e_});
              _stack.emplace_back(_call{l_.get(), l.get()});
            } else {
              _result = false;
            }
          }
        }
      } else {
        auto [e, e_] = std::move(std::get<_after_equal>(_popped));
        _stack.pop_back();
        _result = cmp(e, e_) && _result;
      }
    }
    return _result;
  }

  template <typename T1, typename T2, typename F0>
  static t<T2> map(F0 &&f, const List<std::pair<typename X::t, T1>> &m) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<t<T2>> _root{};
    std::shared_ptr<t<T2>> *_write = nullptr;
    const List<std::pair<typename X::t, T1>> *cur_m = &m;
    while (true) {
      if (std::holds_alternative<
              typename List<std::pair<typename X::t, T1>>::Nil>(cur_m->v())) {
        auto _value = List<std::pair<typename X::t, T2>>::nil();
        (_write ? *(*_write = std::make_shared<t<T2>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[p, m_] =
            std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                cur_m->v());
        const auto &[k, e] = p;
        auto _cell = typename List<std::pair<typename X::t, T2>>::Cons(
            std::make_pair(k, f(e)), nullptr);
        t<T2> &_node =
            _write ? *(*_write = std::make_shared<t<T2>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write =
            &std::get<typename List<std::pair<typename X::t, T2>>::Cons>(
                _node.v_mut())
                .l;
        cur_m = m_.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  template <typename T1, typename T2, typename F0>
  static t<T2> mapi(F0 &&f, const List<std::pair<typename X::t, T1>> &m) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<t<T2>> _root{};
    std::shared_ptr<t<T2>> *_write = nullptr;
    const List<std::pair<typename X::t, T1>> *cur_m = &m;
    while (true) {
      if (std::holds_alternative<
              typename List<std::pair<typename X::t, T1>>::Nil>(cur_m->v())) {
        auto _value = List<std::pair<typename X::t, T2>>::nil();
        (_write ? *(*_write = std::make_shared<t<T2>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[p, m_] =
            std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                cur_m->v());
        const auto &[k, e] = p;
        auto _cell = typename List<std::pair<typename X::t, T2>>::Cons(
            std::make_pair(k, f(k, e)), nullptr);
        t<T2> &_node =
            _write ? *(*_write = std::make_shared<t<T2>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write =
            &std::get<typename List<std::pair<typename X::t, T2>>::Cons>(
                _node.v_mut())
                .l;
        cur_m = m_.get();
        continue;
      }
    }
    return std::move(*_root);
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
    // Explicit stack for the non-tail recursion of map2_l.
    struct _call {
      const List<std::pair<typename X::t, T1>> *m;
    };

    struct _after_map2_l {
      typename X::t k;
      T1 e;
    };

    using _frame = std::variant<_call, _after_map2_l>;
    t<T3> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<std::pair<typename X::t, T1>> &m = *m_ptr;
        if (std::holds_alternative<
                typename List<std::pair<typename X::t, T1>>::Nil>(m.v())) {
          _result = List<std::pair<typename X::t, T3>>::nil();
        } else {
          const auto &[p, l] = std::get<
              typename List<std::pair<typename X::t, T1>>::Cons>(m.v());
          const auto &[k, e] = p;
          _stack.emplace_back(_after_map2_l{k, e});
          _stack.emplace_back(_call{l.get()});
        }
      } else {
        auto [k, e] = std::move(std::get<_after_map2_l>(_popped));
        _stack.pop_back();
        _result = option_cons<T3>(
            std::move(k), f(std::make_optional<T1>(e), std::optional<T2>()),
            std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static t<T3> map2_r(F0 &&f, const List<std::pair<typename X::t, T2>> &m_) {
    // Explicit stack for the non-tail recursion of map2_r.
    struct _call {
      const List<std::pair<typename X::t, T2>> *m_;
    };

    struct _after_map2_r {
      typename X::t k;
      T2 e_;
    };

    using _frame = std::variant<_call, _after_map2_r>;
    t<T3> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m_});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr_] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<std::pair<typename X::t, T2>> &m_ = *m_ptr_;
        if (std::holds_alternative<
                typename List<std::pair<typename X::t, T2>>::Nil>(m_.v())) {
          _result = List<std::pair<typename X::t, T3>>::nil();
        } else {
          const auto &[p, l_] =
              std::get<typename List<std::pair<typename X::t, T2>>::Cons>(
                  m_.v());
          const auto &[k, e_] = p;
          _stack.emplace_back(_after_map2_r{k, e_});
          _stack.emplace_back(_call{l_.get()});
        }
      } else {
        auto [k, e_] = std::move(std::get<_after_map2_r>(_popped));
        _stack.pop_back();
        _result = option_cons<T3>(
            std::move(k), f(std::optional<T1>(), std::make_optional<T2>(e_)),
            std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static t<T3> map2(F0 &&f, List<std::pair<typename X::t, T1>> m,
                    const t<T2> &x) {
    // Explicit stack for the non-tail recursion of map2.
    struct _call {
      const t<T2> *x;
      List<std::pair<typename X::t, T1>> m;
    };

    struct _call_map2_aux {
      const List<std::pair<typename X::t, T2>> *m_;
      T1 e;
      std::decay_t<F0> f;
      typename X::t k;
      std::shared_ptr<List<std::pair<typename X::t, T1>>> l;
      List<std::pair<typename X::t, T1>> m;
    };

    struct _after_map2 {
      std::decay_t<F0> f;
      T1 e;
      typename X::t k;
    };

    struct _after_map2_in_EQ {
      std::decay_t<F0> f;
      T1 e;
      T2 e_;
      typename X::t k;
    };

    struct _after_map2_aux {
      std::decay_t<F0> f;
      typename X::t k_;
      T2 e_;
    };

    using _frame = std::variant<_call, _call_map2_aux, _after_map2,
                                _after_map2_in_EQ, _after_map2_aux>;
    t<T3> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&x, std::move(m)});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [x_ptr, m] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const t<T2> &x = *x_ptr;
        if (std::holds_alternative<
                typename List<std::pair<typename X::t, T1>>::Nil>(m.v_mut())) {
          _result = map2_r<T1, T2, T3>(f, x);
        } else {
          auto &[p, l] =
              std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                  m.v_mut());
          const auto &[k, e] = p;
          _stack.emplace_back(_call_map2_aux{&x, e, f, k, l, m});
        }
      } else if (std::holds_alternative<_call_map2_aux>(_popped)) {
        auto [m_ptr_, e, f, k, l, m] =
            std::move(std::get<_call_map2_aux>(_popped));
        _stack.pop_back();
        const List<std::pair<typename X::t, T2>> &m_ = *m_ptr_;
        if (std::holds_alternative<
                typename List<std::pair<typename X::t, T2>>::Nil>(m_.v())) {
          _result = map2_l<T1, T2, T3>(f, m);
        } else {
          const auto &[p0, l_] =
              std::get<typename List<std::pair<typename X::t, T2>>::Cons>(
                  m_.v());
          const auto &[k_, e_] = p0;
          auto &&_sv = X::compare(k, k_);
          if (std::holds_alternative<typename Compare<typename X::t>::LT>(
                  _sv.v())) {
            _stack.emplace_back(_after_map2{f, std::move(e), std::move(k)});
            _stack.emplace_back(_call{&m_, *l});
          } else if (
              std::holds_alternative<typename Compare<typename X::t>::EQ>(
                  _sv.v())) {
            _stack.emplace_back(
                _after_map2_in_EQ{f, std::move(e), e_, std::move(k)});
            _stack.emplace_back(_call{l_.get(), *l});
          } else {
            _stack.emplace_back(_after_map2_aux{f, k_, e_});
            _stack.emplace_back(
                _call_map2_aux{l_.get(), std::move(e), f, std::move(k),
                               std::move(l), std::move(m)});
          }
        }
      } else if (std::holds_alternative<_after_map2>(_popped)) {
        auto [f, e, k] = std::move(std::get<_after_map2>(_popped));
        _stack.pop_back();
        _result = option_cons<T3>(
            k, f(std::make_optional<T1>(e), std::optional<T2>()),
            std::move(_result));
      } else if (std::holds_alternative<_after_map2_in_EQ>(_popped)) {
        auto [f, e, e_, k] = std::move(std::get<_after_map2_in_EQ>(_popped));
        _stack.pop_back();
        _result = option_cons<T3>(
            k, f(std::make_optional<T1>(e), std::make_optional<T2>(e_)),
            std::move(_result));
      } else {
        auto [f, k_, e_] = std::move(std::get<_after_map2_aux>(_popped));
        _stack.pop_back();
        _result = option_cons<T3>(
            std::move(k_), f(std::optional<T1>(), std::make_optional<T2>(e_)),
            std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1, typename T2>
  static t<std::pair<std::optional<T1>, std::optional<T2>>>
  combine(List<std::pair<typename X::t, T1>> m, const t<T2> &x) {
    // Explicit stack for the non-tail recursion of combine.
    struct _call {
      const t<T2> *x;
      List<std::pair<typename X::t, T1>> m;
    };

    struct _call_combine_aux {
      const List<std::pair<typename X::t, T2>> *m_;
      T1 e;
      typename X::t k;
      List<std::pair<typename X::t, T1>> l_value;
      List<std::pair<typename X::t, T1>> m;
    };

    struct _after_combine {
      T1 e;
      typename X::t k;
    };

    struct _after_combine_in_EQ {
      T1 e;
      T2 e_;
      typename X::t k;
    };

    struct _after_combine_aux {
      typename X::t k_;
      T2 e_;
    };

    using _frame = std::variant<_call, _call_combine_aux, _after_combine,
                                _after_combine_in_EQ, _after_combine_aux>;
    t<std::pair<std::optional<T1>, std::optional<T2>>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&x, std::move(m)});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [x_ptr, m] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const t<T2> &x = *x_ptr;
        if (std::holds_alternative<
                typename List<std::pair<typename X::t, T1>>::Nil>(m.v_mut())) {
          _result = map<T2, std::pair<std::optional<T1>, std::optional<T2>>>(
              [](const T2 &e_) {
                return std::make_pair(std::optional<T1>(),
                                      std::make_optional<T2>(e_));
              },
              x);
        } else {
          auto &[p, l] =
              std::get<typename List<std::pair<typename X::t, T1>>::Cons>(
                  m.v_mut());
          const List<std::pair<typename X::t, T1>> &l_value = *l;
          const auto &[k, e] = p;
          _stack.emplace_back(_call_combine_aux{&x, e, k, l_value, m});
        }
      } else if (std::holds_alternative<_call_combine_aux>(_popped)) {
        auto [m_ptr_, e, k, l_value, m] =
            std::move(std::get<_call_combine_aux>(_popped));
        _stack.pop_back();
        const List<std::pair<typename X::t, T2>> &m_ = *m_ptr_;
        if (std::holds_alternative<
                typename List<std::pair<typename X::t, T2>>::Nil>(m_.v())) {
          _result = map<T1, std::pair<std::optional<T1>, std::optional<T2>>>(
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
            _stack.emplace_back(_after_combine{std::move(e), std::move(k)});
            _stack.emplace_back(_call{&m_, std::move(l_value)});
          } else if (
              std::holds_alternative<typename Compare<typename X::t>::EQ>(
                  _sv.v())) {
            _stack.emplace_back(
                _after_combine_in_EQ{std::move(e), e_, std::move(k)});
            _stack.emplace_back(_call{l_.get(), std::move(l_value)});
          } else {
            _stack.emplace_back(_after_combine_aux{k_, e_});
            _stack.emplace_back(
                _call_combine_aux{l_.get(), std::move(e), std::move(k),
                                  std::move(l_value), std::move(m)});
          }
        }
      } else if (std::holds_alternative<_after_combine>(_popped)) {
        auto [e, k] = std::move(std::get<_after_combine>(_popped));
        _stack.pop_back();
        _result = List<std::pair<
            typename X::t,
            std::pair<std::optional<T1>, std::optional<T2>>>>::cons(
            std::make_pair(k, std::make_pair(std::make_optional<T1>(e),
                                             std::optional<T2>())),
            std::move(_result));
      } else if (std::holds_alternative<_after_combine_in_EQ>(_popped)) {
        auto [e, e_, k] = std::move(std::get<_after_combine_in_EQ>(_popped));
        _stack.pop_back();
        _result = List<std::pair<
            typename X::t,
            std::pair<std::optional<T1>, std::optional<T2>>>>::cons(
            std::make_pair(
                k, std::make_pair(std::make_optional<T1>(e),
                                  std::make_optional<T2>(std::move(e_)))),
            std::move(_result));
      } else {
        auto [k_, e_] = std::move(std::get<_after_combine_aux>(_popped));
        _stack.pop_back();
        _result = List<std::pair<
            typename X::t,
            std::pair<std::optional<T1>, std::optional<T2>>>>::cons(
            std::make_pair(std::move(k_), std::make_pair(std::optional<T1>(),
                                                         std::make_optional<T2>(
                                                             std::move(e_)))),
            std::move(_result));
      }
    }
    return _result;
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

/// `nat` is an ordered type with respect to the usual order on natural numbers.
struct Nat_as_OT {
  using t = uint64_t;
  static Compare<uint64_t> compare(uint64_t x, uint64_t y);
  static bool eq_dec(uint64_t n, uint64_t m);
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
    // Explicit stack for the non-tail recursion of tree_rect.
    struct _call {
      const tree<T1> *t0;
    };

    struct _after_first_tree_rect {
      std::shared_ptr<tree<T1>> t1;
      typename X::t k;
      T1 y;
      const tree<T1> *t2;
      typename I::t t3;
    };

    struct _after_second_tree_rect {
      std::shared_ptr<tree<T1>> t1;
      typename X::t k;
      T1 y;
      const tree<T1> *t2;
      typename I::t t3;
      T2 tree_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_tree_rect, _after_second_tree_rect>;
    T2 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t0});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [t0_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &t0 = *t0_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(t0.v())) {
          _result = f;
        } else {
          const auto &[t1, k, y, t2, t3] =
              std::get<typename tree<T1>::Node>(t0.v());
          _stack.emplace_back(_after_first_tree_rect{t1, k, y, t2.get(), t3});
          _stack.emplace_back(_call{t1.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
        auto [t1, k, y, t2_ptr, t3] =
            std::move(std::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        const tree<T1> &t2 = *t2_ptr;
        _stack.emplace_back(
            _after_second_tree_rect{std::move(t1), std::move(k), std::move(y),
                                    &t2, std::move(t3), std::move(_result)});
        _stack.emplace_back(_call{&t2});
      } else {
        auto [t1, k, y, t2_ptr, t3, tree_rect_result] =
            std::move(std::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        const tree<T1> &t2 = *t2_ptr;
        _result = f0(*t1, std::move(tree_rect_result), k, y, t2,
                     std::move(_result), t3);
      }
    }
    return _result;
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

  template <typename T1> static uint64_t cardinal(const tree<T1> &m) {
    // Explicit stack for the non-tail recursion of cardinal.
    struct _call {
      const tree<T1> *m;
    };

    struct _after_first_cardinal {
      const tree<T1> *r;
    };

    struct _after_second_cardinal {
      uint64_t cardinal_l;
    };

    using _frame =
        std::variant<_call, _after_first_cardinal, _after_second_cardinal>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &m = *m_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
          _result = 0;
        } else {
          const auto &[l, _, _, r, _] =
              std::get<typename tree<T1>::Node>(m.v());
          _stack.emplace_back(_after_first_cardinal{r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_cardinal>(_popped)) {
        auto [r_ptr] = std::move(std::get<_after_first_cardinal>(_popped));
        _stack.pop_back();
        const tree<T1> &r = *r_ptr;
        _stack.emplace_back(_after_second_cardinal{_result});
        _stack.emplace_back(_call{&r});
      } else {
        auto [cardinal_l] =
            std::move(std::get<_after_second_cardinal>(_popped));
        _stack.pop_back();
        _result = cardinal_l + _result + 1;
      }
    }
    return _result;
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
    // Tail recursion as a loop.
    const tree<T1> *cur_m = &m;
    while (true) {
      if (std::holds_alternative<typename tree<T1>::Leaf>(cur_m->v())) {
        return false;
      } else {
        const auto &[l, y, _, r, _] =
            std::get<typename tree<T1>::Node>(cur_m->v());
        auto &&_sv = X::compare(x, y);
        if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
          cur_m = l.get();
        } else if (std::holds_alternative<typename Compare<typename X::t>::EQ>(
                       _sv.v())) {
          return true;
        } else {
          cur_m = r.get();
        }
      }
    }
  }

  template <typename T1>
  static std::optional<T1> find(typename X::t x, const tree<T1> &m) {
    // Tail recursion as a loop.
    const tree<T1> *cur_m = &m;
    while (true) {
      if (std::holds_alternative<typename tree<T1>::Leaf>(cur_m->v())) {
        return std::optional<T1>();
      } else {
        const auto &[l, y, d, r, _] =
            std::get<typename tree<T1>::Node>(cur_m->v());
        auto &&_sv = X::compare(x, y);
        if (std::holds_alternative<typename Compare<typename X::t>::LT>(_sv.v())) {
          cur_m = l.get();
        } else if (std::holds_alternative<typename Compare<typename X::t>::EQ>(
                       _sv.v())) {
          return std::make_optional<T1>(d);
        } else {
          cur_m = r.get();
        }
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
    // Explicit stack for the non-tail recursion of add.
    struct _call {
      const tree<T1> *m;
    };

    struct _after_add {
      typename X::t y;
      T1 d_;
      std::shared_ptr<tree<T1>> r;
    };

    struct _after_add_in_GT {
      std::shared_ptr<tree<T1>> l;
      typename X::t y;
      T1 d_;
    };

    using _frame = std::variant<_call, _after_add, _after_add_in_GT>;
    tree<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &m = *m_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
          _result =
              tree<T1>::node(tree<T1>::leaf(), x, d, tree<T1>::leaf(), I::_1);
        } else {
          const auto &[l, y, d_, r, h] =
              std::get<typename tree<T1>::Node>(m.v());
          auto &&_sv = X::compare(x, y);
          if (std::holds_alternative<typename Compare<typename X::t>::LT>(
                  _sv.v())) {
            _stack.emplace_back(_after_add{y, d_, r});
            _stack.emplace_back(_call{l.get()});
          } else if (
              std::holds_alternative<typename Compare<typename X::t>::EQ>(
                  _sv.v())) {
            _result = tree<T1>::node(crane::shared_child(l), y, d,
                                     crane::shared_child(r), h);
          } else {
            _stack.emplace_back(_after_add_in_GT{l, y, d_});
            _stack.emplace_back(_call{r.get()});
          }
        }
      } else if (std::holds_alternative<_after_add>(_popped)) {
        auto [y, d_, r] = std::move(std::get<_after_add>(_popped));
        _stack.pop_back();
        _result = bal<T1>(_result, std::move(y), d_, *r);
      } else {
        auto [l, y, d_] = std::move(std::get<_after_add_in_GT>(_popped));
        _stack.pop_back();
        _result = bal<T1>(*l, std::move(y), d_, _result);
      }
    }
    return _result;
  }

  template <typename T1>
  static std::pair<tree<T1>, std::pair<key, T1>>
  remove_min(const tree<T1> &l, typename X::t x, const T1 &d,
             const tree<T1> &r) {
    // Explicit stack for the non-tail recursion of remove_min.
    struct _call {
      const tree<T1> *r;
      T1 d;
      typename X::t x;
      const tree<T1> *l;
    };

    struct _after_remove_min {
      typename X::t x;
      T1 d;
      tree<T1> r;
    };

    using _frame = std::variant<_call, _after_remove_min>;
    std::pair<tree<T1>, std::pair<key, T1>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&r, d, std::move(x), &l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [r_ptr, d, x, l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &r = *r_ptr;
        const tree<T1> &l = *l_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(l.v())) {
          _result =
              std::make_pair(r, std::make_pair(std::move(x), std::move(d)));
        } else {
          const auto &[ll, lx, ld, lr, _] =
              std::get<typename tree<T1>::Node>(l.v());
          _stack.emplace_back(_after_remove_min{std::move(x), d, r});
          _stack.emplace_back(_call{lr.get(), ld, lx, ll.get()});
        }
      } else {
        auto [x, d, r] = std::move(std::get<_after_remove_min>(_popped));
        _stack.pop_back();
        auto [l_, m] = std::move(_result);
        _result = std::make_pair(bal<T1>(l_, std::move(x), d, r), std::move(m));
      }
    }
    return _result;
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
    // Explicit stack for the non-tail recursion of remove.
    struct _call {
      const tree<T1> *m;
    };

    struct _after_remove {
      typename X::t y;
      T1 d;
      std::shared_ptr<tree<T1>> r;
    };

    struct _after_remove_in_GT {
      std::shared_ptr<tree<T1>> l;
      typename X::t y;
      T1 d;
    };

    using _frame = std::variant<_call, _after_remove, _after_remove_in_GT>;
    tree<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &m = *m_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
          _result = tree<T1>::leaf();
        } else {
          const auto &[l, y, d, r, _] =
              std::get<typename tree<T1>::Node>(m.v());
          auto &&_sv = X::compare(x, y);
          if (std::holds_alternative<typename Compare<typename X::t>::LT>(
                  _sv.v())) {
            _stack.emplace_back(_after_remove{y, d, r});
            _stack.emplace_back(_call{l.get()});
          } else if (
              std::holds_alternative<typename Compare<typename X::t>::EQ>(
                  _sv.v())) {
            _result = merge<T1>(*l, *r);
          } else {
            _stack.emplace_back(_after_remove_in_GT{l, y, d});
            _stack.emplace_back(_call{r.get()});
          }
        }
      } else if (std::holds_alternative<_after_remove>(_popped)) {
        auto [y, d, r] = std::move(std::get<_after_remove>(_popped));
        _stack.pop_back();
        _result = bal<T1>(_result, std::move(y), d, *r);
      } else {
        auto [l, y, d] = std::move(std::get<_after_remove_in_GT>(_popped));
        _stack.pop_back();
        _result = bal<T1>(*l, std::move(y), d, _result);
      }
    }
    return _result;
  }

  template <typename T1>
  static tree<T1> join(tree<T1> l, key x, T1 x0, const tree<T1> &x1) {
    // Explicit stack for the non-tail recursion of join.
    struct _call {
      const tree<T1> *x1;
      tree<T1> l;
    };

    struct _call_join_aux {
      const tree<T1> *r;
      tree<T1> l;
      T1 ld;
      typename I::t lh;
      std::shared_ptr<tree<T1>> ll;
      std::shared_ptr<tree<T1>> lr;
      typename X::t lx;
      key x;
      T1 x0;
    };

    struct _after_join {
      std::shared_ptr<tree<T1>> ll;
      typename X::t lx;
      T1 ld;
    };

    struct _after_join_aux {
      typename X::t rx;
      T1 rd;
      std::shared_ptr<tree<T1>> rr;
    };

    using _frame =
        std::variant<_call, _call_join_aux, _after_join, _after_join_aux>;
    tree<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&x1, std::move(l)});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [x1_ptr, l] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &x1 = *x1_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(l.v_mut())) {
          _result = add<T1>(x, x0, x1);
        } else {
          auto &[ll, lx, ld, lr, lh] =
              std::get<typename tree<T1>::Node>(l.v_mut());
          _stack.emplace_back(_call_join_aux{&x1, l, ld, lh, ll, lr, lx, x,
                                             x0});
        }
      } else if (std::holds_alternative<_call_join_aux>(_popped)) {
        auto [r_ptr, l, ld, lh, ll, lr, lx, x, x0] =
            std::move(std::get<_call_join_aux>(_popped));
        _stack.pop_back();
        const tree<T1> &r = *r_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(r.v())) {
          _result = add<T1>(x, x0, l);
        } else {
          const auto &[rl, rx, rd, rr, rh] =
              std::get<typename tree<T1>::Node>(r.v());
          if (I::gt_le_dec(lh, I::add(rh, I::_2))) {
            _stack.emplace_back(
                _after_join{std::move(ll), std::move(lx), std::move(ld)});
            _stack.emplace_back(_call{&r, *lr});
          } else if (I::gt_le_dec(rh, I::add(lh, I::_2))) {
            _stack.emplace_back(_after_join_aux{rx, rd, rr});
            _stack.emplace_back(_call_join_aux{
                rl.get(), std::move(l), std::move(ld), std::move(lh),
                std::move(ll), std::move(lr), std::move(lx), x, x0});
          } else {
            _result = create<T1>(l, x, x0, r);
          }
        }
      } else if (std::holds_alternative<_after_join>(_popped)) {
        auto [ll, lx, ld] = std::move(std::get<_after_join>(_popped));
        _stack.pop_back();
        _result = bal<T1>(*ll, lx, ld, _result);
      } else {
        auto [rx, rd, rr] = std::move(std::get<_after_join_aux>(_popped));
        _stack.pop_back();
        _result = bal<T1>(_result, std::move(rx), rd, *rr);
      }
    }
    return _result;
  }

  template <typename elt> struct triple {
    tree<elt> t_left;
    std::optional<elt> t_opt;
    tree<elt> t_right;
  };

  template <typename T1>
  static triple<T1> split(typename X::t x, const tree<T1> &m) {
    // Explicit stack for the non-tail recursion of split.
    struct _call {
      const tree<T1> *m;
    };

    struct _after_split {
      typename X::t y;
      T1 d;
      std::shared_ptr<tree<T1>> r;
    };

    struct _after_split_in_GT {
      std::shared_ptr<tree<T1>> l;
      typename X::t y;
      T1 d;
    };

    using _frame = std::variant<_call, _after_split, _after_split_in_GT>;
    triple<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &m = *m_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
          _result = triple<T1>{tree<T1>::leaf(), std::optional<T1>(),
                               tree<T1>::leaf()};
        } else {
          const auto &[l, y, d, r, _] =
              std::get<typename tree<T1>::Node>(m.v());
          auto &&_sv = X::compare(x, y);
          if (std::holds_alternative<typename Compare<typename X::t>::LT>(
                  _sv.v())) {
            _stack.emplace_back(_after_split{y, d, r});
            _stack.emplace_back(_call{l.get()});
          } else if (
              std::holds_alternative<typename Compare<typename X::t>::EQ>(
                  _sv.v())) {
            _result = triple<T1>{*l, std::make_optional<T1>(d), *r};
          } else {
            _stack.emplace_back(_after_split_in_GT{l, y, d});
            _stack.emplace_back(_call{r.get()});
          }
        }
      } else if (std::holds_alternative<_after_split>(_popped)) {
        auto [y, d, r] = std::move(std::get<_after_split>(_popped));
        _stack.pop_back();
        auto _cs = std::move(_result);
        tree<T1> ll = std::move(_cs).t_left;
        std::optional<T1> o = std::move(_cs).t_opt;
        tree<T1> rl = std::move(_cs).t_right;
        _result =
            triple<T1>{std::move(ll), std::move(o),
                       join<T1>(std::move(rl), std::move(y), std::move(d), *r)};
      } else {
        auto [l, y, d] = std::move(std::get<_after_split_in_GT>(_popped));
        _stack.pop_back();
        auto _cs = std::move(_result);
        tree<T1> rl = std::move(_cs).t_left;
        std::optional<T1> o = std::move(_cs).t_opt;
        tree<T1> rr = std::move(_cs).t_right;
        _result = triple<T1>{join<T1>(*l, std::move(y), std::move(d), rl),
                             std::move(o), std::move(rr)};
      }
    }
    return _result;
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
    // Explicit stack for the non-tail recursion of elements_aux.
    struct _call {
      const tree<T1> *m;
      List<std::pair<typename X::t, T1>> acc;
    };

    struct _after_first_elements_aux {
      const tree<T1> *l;
      typename X::t x;
      T1 d;
    };

    using _frame = std::variant<_call, _after_first_elements_aux>;
    List<std::pair<key, T1>> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m, std::move(acc)});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr, acc] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &m = *m_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
          _result = std::move(acc);
        } else {
          const auto &[l, x, d, r, _] =
              std::get<typename tree<T1>::Node>(m.v());
          _stack.emplace_back(_after_first_elements_aux{l.get(), x, d});
          _stack.emplace_back(_call{r.get(), std::move(acc)});
        }
      } else {
        auto [l_ptr, x, d] =
            std::move(std::get<_after_first_elements_aux>(_popped));
        _stack.pop_back();
        const tree<T1> &l = *l_ptr;
        _stack.emplace_back(
            _call{&l, List<std::pair<typename X::t, T1>>::cons(
                          std::make_pair(std::move(x), std::move(d)),
                          std::move(_result))});
      }
    }
    return _result;
  }

  /// then `elements` is an instantiation with an empty `acc`
  template <typename T1>
  static List<std::pair<key, T1>> elements(const tree<T1> &m) {
    return elements_aux<T1>(List<std::pair<key, T1>>::nil(), m);
  }

  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<T2, F0 &, typename X::t &, T1 &, T2 &&>
  static T2 fold(F0 &&f, const tree<T1> &m, T2 a) {
    // Explicit stack for the non-tail recursion of fold.
    struct _call {
      T2 a;
      const tree<T1> *m;
    };

    struct _after_first_fold {
      typename X::t x;
      T1 d;
      const tree<T1> *r;
    };

    using _frame = std::variant<_call, _after_first_fold>;
    T2 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{std::move(a), &m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [a, m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &m = *m_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
          _result = std::move(a);
        } else {
          const auto &[l, x, d, r, _] =
              std::get<typename tree<T1>::Node>(m.v());
          _stack.emplace_back(_after_first_fold{x, d, r.get()});
          _stack.emplace_back(_call{std::move(a), l.get()});
        }
      } else {
        auto [x, d, r_ptr] = std::move(std::get<_after_first_fold>(_popped));
        _stack.pop_back();
        const tree<T1> &r = *r_ptr;
        _stack.emplace_back(_call{f(x, d, std::move(_result)), &r});
      }
    }
    return _result;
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
    // Explicit stack for the non-tail recursion of enumeration_rect.
    struct _call {
      const enumeration<T1> *e;
    };

    struct _after_enumeration_rect {
      typename X::t k;
      T1 e0;
      tree<T1> t0;
      std::shared_ptr<enumeration<T1>> e1;
    };

    using _frame = std::variant<_call, _after_enumeration_rect>;
    T2 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&e});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [e_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const enumeration<T1> &e = *e_ptr;
        if (std::holds_alternative<typename enumeration<T1>::End>(e.v())) {
          _result = f;
        } else {
          const auto &[k, e0, t0, e1] =
              std::get<typename enumeration<T1>::More>(e.v());
          _stack.emplace_back(_after_enumeration_rect{k, e0, t0, e1});
          _stack.emplace_back(_call{e1.get()});
        }
      } else {
        auto [k, e0, t0, e1] =
            std::move(std::get<_after_enumeration_rect>(_popped));
        _stack.pop_back();
        _result = f0(k, e0, t0, *e1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1, typename T2, typename F1>
  static T2 enumeration_rec(T2 f, F1 &&f0, const enumeration<T1> &e) {
    return enumeration_rect<T1, T2>(std::move(f), f0, e);
  }

  /// `cons m e` adds the elements of tree @p m on the head of enumeration @p e.
  template <typename T1>
  static enumeration<T1> cons(const tree<T1> &m, enumeration<T1> e) {
    // Tail recursion as a loop.
    enumeration<T1> cur_e = std::move(e);
    const tree<T1> *cur_m = &m;
    while (true) {
      if (std::holds_alternative<typename tree<T1>::Leaf>(cur_m->v())) {
        return cur_e;
      } else {
        const auto &[l, x, d, r, _] =
            std::get<typename tree<T1>::Node>(cur_m->v());
        cur_e = enumeration<T1>::more(x, d, *r, std::move(cur_e));
        cur_m = l.get();
      }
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
    // Tail recursion as a loop.
    std::type_identity_t<crane::fn<bool(enumeration<T1>)>> cur_cont = cont;
    const tree<T1> *cur_m1 = &m1;
    while (true) {
      if (std::holds_alternative<typename tree<T1>::Leaf>(cur_m1->v())) {
        return cur_cont(e2);
      } else {
        const auto &[l1, x1, d1, r1, _] =
            std::get<typename tree<T1>::Node>(cur_m1->v());
        const tree<T1> &l1_value = *l1;
        const tree<T1> &r1_value = *r1;
        cur_cont = [=, d1 = d1, r1_value = r1_value, x1 = x1](
            enumeration<T1> _x0) -> bool {
          return equal_more<T1>(
              cmp,
              x1,
              d1,
              [=, cmp = cmp, cur_cont = cur_cont, r1_value = r1_value](
                  enumeration<T1> _x0) -> bool {
                return equal_cont<T1>(cmp, r1_value, cur_cont, _x0);
              },
              _x0);
        };
        cur_m1 = &l1_value;
      }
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
    requires std::is_invocable_r_v<T2, F0 &, T1 &>
  static tree<T2> map(F0 &&f, const tree<T1> &m) {
    // Explicit stack for the non-tail recursion of map.
    struct _call {
      const tree<T1> *m;
    };

    struct _after_first_map {
      typename X::t x;
      T1 d;
      const tree<T1> *r;
      typename I::t h;
    };

    struct _after_second_map {
      typename X::t x;
      T1 d;
      typename I::t h;
      tree<T2> map_result;
    };

    using _frame = std::variant<_call, _after_first_map, _after_second_map>;
    tree<T2> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &m = *m_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
          _result = tree<T2>::leaf();
        } else {
          const auto &[l, x, d, r, h] =
              std::get<typename tree<T1>::Node>(m.v());
          _stack.emplace_back(_after_first_map{x, d, r.get(), h});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_map>(_popped)) {
        auto [x, d, r_ptr, h] = std::move(std::get<_after_first_map>(_popped));
        _stack.pop_back();
        const tree<T1> &r = *r_ptr;
        _stack.emplace_back(_after_second_map{std::move(x), std::move(d),
                                              std::move(h),
                                              std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else {
        auto [x, d, h, map_result] =
            std::move(std::get<_after_second_map>(_popped));
        _stack.pop_back();
        _result = tree<T2>::node(std::move(map_result), std::move(x), f(d),
                                 std::move(_result), std::move(h));
      }
    }
    return _result;
  }

  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<T2, F0 &, typename X::t &, T1 &>
  static tree<T2> mapi(F0 &&f, const tree<T1> &m) {
    // Explicit stack for the non-tail recursion of mapi.
    struct _call {
      const tree<T1> *m;
    };

    struct _after_first_mapi {
      typename X::t x;
      T1 d;
      const tree<T1> *r;
      typename I::t h;
    };

    struct _after_second_mapi {
      typename X::t x;
      T1 d;
      typename I::t h;
      tree<T2> mapi_result;
    };

    using _frame = std::variant<_call, _after_first_mapi, _after_second_mapi>;
    tree<T2> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &m = *m_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
          _result = tree<T2>::leaf();
        } else {
          const auto &[l, x, d, r, h] =
              std::get<typename tree<T1>::Node>(m.v());
          _stack.emplace_back(_after_first_mapi{x, d, r.get(), h});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_mapi>(_popped)) {
        auto [x, d, r_ptr, h] = std::move(std::get<_after_first_mapi>(_popped));
        _stack.pop_back();
        const tree<T1> &r = *r_ptr;
        _stack.emplace_back(
            _after_second_mapi{std::move(x), std::move(d), std::move(h),
                               std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else {
        auto [x, d, h, mapi_result] =
            std::move(std::get<_after_second_mapi>(_popped));
        _stack.pop_back();
        _result = tree<T2>::node(std::move(mapi_result), x, f(x, d),
                                 std::move(_result), std::move(h));
      }
    }
    return _result;
  }

  template <typename T1, typename T2, typename F0>
    requires std::is_invocable_r_v<std::optional<T2>, F0 &,
                                   const typename X::t &, const T1 &>
  static tree<T2> map_option(F0 &&f, const tree<T1> &m) {
    // Explicit stack for the non-tail recursion of map_option.
    struct _call {
      const tree<T1> *m;
    };

    struct _after_first_map_option {
      typename X::t x;
      const tree<T1> *r;
      T2 d_;
    };

    struct _after_second_map_option {
      typename X::t x;
      T2 d_;
      tree<T2> map_option_result;
    };

    struct _after_first_map_option_in_None {
      const tree<T1> *r;
    };

    struct _after_second_map_option_in_None {
      tree<T2> map_option_result;
    };

    using _frame = std::variant<
        _call, _after_first_map_option, _after_second_map_option,
        _after_first_map_option_in_None, _after_second_map_option_in_None>;
    tree<T2> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &m = *m_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(m.v())) {
          _result = tree<T2>::leaf();
        } else {
          const auto &[l, x, d, r, _] =
              std::get<typename tree<T1>::Node>(m.v());
          auto _cs = f(x, d);
          if (_cs.has_value()) {
            const T2 &d_ = *_cs;
            _stack.emplace_back(_after_first_map_option{x, r.get(), d_});
          } else {
            _stack.emplace_back(_after_first_map_option_in_None{r.get()});
          }
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_map_option>(_popped)) {
        auto [x, r_ptr, d_] =
            std::move(std::get<_after_first_map_option>(_popped));
        _stack.pop_back();
        const tree<T1> &r = *r_ptr;
        _stack.emplace_back(_after_second_map_option{
            std::move(x), std::move(d_), std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else if (std::holds_alternative<_after_second_map_option>(_popped)) {
        auto [x, d_, map_option_result] =
            std::move(std::get<_after_second_map_option>(_popped));
        _stack.pop_back();
        _result = join<T2>(std::move(map_option_result), std::move(x),
                           std::move(d_), _result);
      } else if (std::holds_alternative<_after_first_map_option_in_None>(
                     _popped)) {
        auto [r_ptr] =
            std::move(std::get<_after_first_map_option_in_None>(_popped));
        _stack.pop_back();
        const tree<T1> &r = *r_ptr;
        _stack.emplace_back(
            _after_second_map_option_in_None{std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else {
        auto [map_option_result] =
            std::move(std::get<_after_second_map_option_in_None>(_popped));
        _stack.pop_back();
        _result = concat<T2>(std::move(map_option_result), _result);
      }
    }
    return _result;
  }

  template <typename T1, typename T2, typename T3, typename F0, typename F1,
            typename F2>
    requires std::is_invocable_r_v<std::optional<T3>, F0 &,
                                   const typename X::t &, const T1 &,
                                   std::optional<T2> &&> &&
             std::is_invocable_r_v<tree<T3>, F1 &, const tree<T1> &> &&
             std::is_invocable_r_v<tree<T3>, F2 &, tree<T2> &&>
  static tree<T3> map2_opt(F0 &&f, F1 &&mapl, F2 &&mapr, const tree<T1> &m1,
                           const tree<T2> &m2) {
    // Explicit stack for the non-tail recursion of map2_opt.
    struct _call {
      tree<T2> m2;
      const tree<T1> *m1;
    };

    struct _after_first_map2_opt {
      typename X::t x1;
      const tree<T1> *r1;
      tree<T2> r2_;
      T3 e;
    };

    struct _after_second_map2_opt {
      typename X::t x1;
      T3 e;
      tree<T3> map2_opt_result;
    };

    struct _after_first_map2_opt_in_None {
      const tree<T1> *r1;
      tree<T2> r2_;
    };

    struct _after_second_map2_opt_in_None {
      tree<T3> map2_opt_result;
    };

    using _frame = std::variant<
        _call, _after_first_map2_opt, _after_second_map2_opt,
        _after_first_map2_opt_in_None, _after_second_map2_opt_in_None>;
    tree<T3> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{m2, &m1});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m2, m1_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &m1 = *m1_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(m1.v())) {
          _result = mapr(std::move(m2));
        } else {
          const auto &[l1, x1, d1, r1, _] =
              std::get<typename tree<T1>::Node>(m1.v());
          if (std::holds_alternative<typename tree<T2>::Leaf>(m2.v())) {
            _result = mapl(m1);
          } else {
            auto _cs = split<T2>(x1, m2);
            tree<T2> l2_ = std::move(_cs).t_left;
            std::optional<T2> o2 = std::move(_cs).t_opt;
            tree<T2> r2_ = std::move(_cs).t_right;
            auto _cs1 = f(x1, d1, std::move(o2));
            if (_cs1.has_value()) {
              const T3 &e = *_cs1;
              _stack.emplace_back(
                  _after_first_map2_opt{x1, r1.get(), std::move(r2_), e});
            } else {
              _stack.emplace_back(
                  _after_first_map2_opt_in_None{r1.get(), std::move(r2_)});
            }
            _stack.emplace_back(_call{std::move(l2_), l1.get()});
          }
        }
      } else if (std::holds_alternative<_after_first_map2_opt>(_popped)) {
        auto [x1, r1_ptr, r2_, e] =
            std::move(std::get<_after_first_map2_opt>(_popped));
        _stack.pop_back();
        const tree<T1> &r1 = *r1_ptr;
        _stack.emplace_back(_after_second_map2_opt{std::move(x1), std::move(e),
                                                   std::move(_result)});
        _stack.emplace_back(_call{std::move(r2_), &r1});
      } else if (std::holds_alternative<_after_second_map2_opt>(_popped)) {
        auto [x1, e, map2_opt_result] =
            std::move(std::get<_after_second_map2_opt>(_popped));
        _stack.pop_back();
        _result = join<T3>(std::move(map2_opt_result), std::move(x1),
                           std::move(e), _result);
      } else if (std::holds_alternative<_after_first_map2_opt_in_None>(_popped)) {
        auto [r1_ptr, r2_] =
            std::move(std::get<_after_first_map2_opt_in_None>(_popped));
        _stack.pop_back();
        const tree<T1> &r1 = *r1_ptr;
        _stack.emplace_back(_after_second_map2_opt_in_None{std::move(_result)});
        _stack.emplace_back(_call{std::move(r2_), &r1});
      } else {
        auto [map2_opt_result] =
            std::move(std::get<_after_second_map2_opt_in_None>(_popped));
        _stack.pop_back();
        _result = concat<T3>(std::move(map2_opt_result), _result);
      }
    }
    return _result;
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
      // Explicit stack for the non-tail recursion of flatten_e.
      struct _call {
        const enumeration<T1> *e;
      };

      struct _after_flatten_e {
        typename X::t x;
        T1 e0;
        tree<T1> t0;
      };

      using _frame = std::variant<_call, _after_flatten_e>;
      List<std::pair<key, T1>> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{&e});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [e_ptr] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const enumeration<T1> &e = *e_ptr;
          if (std::holds_alternative<typename enumeration<T1>::End>(e.v())) {
            _result = List<std::pair<typename X::t, T1>>::nil();
          } else {
            const auto &[x, e0, t0, r] =
                std::get<typename enumeration<T1>::More>(e.v());
            _stack.emplace_back(_after_flatten_e{x, e0, t0});
            _stack.emplace_back(_call{r.get()});
          }
        } else {
          auto [x, e0, t0] = std::move(std::get<_after_flatten_e>(_popped));
          _stack.pop_back();
          _result = List<std::pair<typename X::t, T1>>::cons(
              std::make_pair(std::move(x), std::move(e0)),
              elements<T1>(t0).app(std::move(_result)));
        }
      }
      return _result;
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

  template <typename T1> static uint64_t cardinal(const bst<T1> &m) {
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

/// A node of the forest: its parent and its rank.
using node = std::pair<uint64_t, uint64_t>;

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

/// Makes each element from @p i up to `n - 1` a root of rank 0. It recurses on
/// the accessibility of `n - i`, which is erased, and is a tail call: it
/// extracts to a loop writing the cells in place.
void init_ST(std::span<std::pair<uint64_t, uint64_t>> a, uint64_t n,
             uint64_t i);
/// `Acc_intro_generator` puts `2^10` layers of `Acc_intro` in front of `lt_wf`,
/// so that make_ST also computes in Rocq.
std::shared_ptr<std::vector<node>> make_ST(uint64_t n);
uint64_t find_ST(std::span<std::pair<uint64_t, uint64_t>> a, uint64_t fuel,
                 uint64_t x);
void union_ST(uint64_t n, std::span<std::pair<uint64_t, uint64_t>> a,
              uint64_t x, uint64_t y);
bool same_ST(uint64_t n, std::span<std::pair<uint64_t, uint64_t>> a, uint64_t x,
             uint64_t y);
List<bool> run_ST(uint64_t n, std::span<std::pair<uint64_t, uint64_t>> a,
                  const List<Op> &ops);
/// Answers to the `Same` queries of @p ops, on @p n elements.
List<bool> union_find_ST(uint64_t n, const List<Op> &ops);
using NatMap = Make<Nat_as_OT>;
using uf = NatMap::t<node>;
[[gnu::used]] inline const uf empty_uf = NatMap::empty<node>();
node get(const NatMap::bst<std::pair<uint64_t, uint64_t>> &s, uint64_t x);
std::pair<uint64_t, uf>
find_fun(uint64_t fuel, const NatMap::bst<std::pair<uint64_t, uint64_t>> &s,
         uint64_t x);
uf union_fun(uint64_t n, const NatMap::bst<std::pair<uint64_t, uint64_t>> &s,
             uint64_t x, uint64_t y);
std::pair<bool, uf>
same_fun(uint64_t n, const NatMap::bst<std::pair<uint64_t, uint64_t>> &s,
         uint64_t x, uint64_t y);
List<bool> run_fun(uint64_t n,
                   const NatMap::bst<std::pair<uint64_t, uint64_t>> &s,
                   const List<Op> &ops);

struct UnionFind {
  /// The ST side is extracted one function per operation: find_ST, union_ST,
  /// same_ST and run_ST take the array, a `std::shared_ptr<std::vector<node>>`,
  /// by const reference, and write its elements through it.
  static List<bool> union_find_ST(uint64_t n, const List<Op> &ops);
  static List<bool> union_find_fun(uint64_t n, const List<Op> &ops);
};
