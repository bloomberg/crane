#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

namespace Datatypes {
/// `Empty_set` is a datatype with no inhabitant.
struct Empty_set {
  Empty_set() = delete;
  crane::obj Empty_set_rect() const;

  template <typename P> P Empty_set_rec() const {
    return this->Empty_set_rect();
  }
};

template <typename P> P unit_rect(P tt) { return tt; }

template <typename P> P unit_rec(P tt) { return unit_rect<P>(std::move(tt)); }

template <typename P> P bool_rect(P true_, P false_, bool b) {
  if (b) {
    return true_;
  }
  return false_;
}

template <typename P> P bool_rec(P true_, P false_, bool b) {
  return bool_rect<P>(std::move(true_), std::move(false_), b);
}

enum class Reflect { REFLECTT, REFLECTF };

template <typename P0>
P0 reflect_rect(const P0 &reflectT, const P0 &reflectF, bool, Reflect r) {
  switch (r) {
  case Reflect::REFLECTT: {
    return reflectT;
  }
  case Reflect::REFLECTF: {
    return reflectF;
  }
  default:
    std::unreachable();
  }
}

template <typename P0>
P0 reflect_rec(const P0 &reflectT, const P0 &reflectF, bool _x, Reflect r) {
  return reflect_rect<P0>(reflectT, reflectF, _x, r);
}

bool implb(bool b1, bool b2);
bool xorb(bool b1, bool b2);

template <typename P> P eq_true_rect(P is_eq_true, bool) { return is_eq_true; }

template <typename P> P eq_true_rec(P is_eq_true, bool _x) {
  return eq_true_rect<P>(std::move(is_eq_true), _x);
}

template <typename P> P eq_true_rew(P is_eq_true, bool _x) {
  return eq_true_rect<P>(std::move(is_eq_true), _x);
}

template <typename P> P eq_true_rew_dep(P is_eq_true, bool _x) {
  return eq_true_rect<P>(std::move(is_eq_true), _x);
}

template <typename P> P eq_true_rew_fwd_dep(bool, P hC) { return hC; }

template <typename P> P eq_true_rew_r(bool _x, P hC) {
  return eq_true_rew_fwd_dep<P>(_x, std::move(hC));
}

template <typename P> P eq_true_rec_r(bool _x, P h) {
  return eq_true_rew_fwd_dep<P>(_x, std::move(h));
}

template <typename P> P eq_true_rect_r(bool _x, P h) {
  return eq_true_rew_fwd_dep<P>(_x, std::move(h));
}

template <typename P, typename F> P nat_rect(P o, F &&s, uint64_t n) {
  if (n == 0) {
    return o;
  }
  uint64_t n0 = n - 1;
  return s(n0, nat_rect<P>(std::move(o), s, n0));
}

template <typename P, typename F> P nat_rec(P o, F &&s, uint64_t n) {
  return nat_rect<P>(std::move(o), s, n);
}

template <typename A, typename P, typename F>
P option_rect(F &&some, P none, const std::optional<A> &o) {
  if (o.has_value()) {
    const A &a = *o;
    return some(a);
  }
  return none;
}

template <typename A, typename P, typename F>
P option_rec(F &&some, P none, const std::optional<A> &o) {
  return option_rect<A, P>(some, std::move(none), o);
}

template <typename A, typename B, typename F>
std::optional<B> option_map(F &&f, const std::optional<A> &o) {
  if (o.has_value()) {
    const A &a = *o;
    return std::make_optional<B>(f(a));
  }
  return std::optional<B>();
}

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

  template <typename T1, typename F, typename G>
    requires std::is_invocable_r_v<T1, F &, const A &> &&
             std::is_invocable_r_v<T1, G &, const B &>
  T1 sum_rect(F &&inl0, G &&inr0) const {
    if (std::holds_alternative<Inl>(this->v())) {
      const auto &[a] = std::get<Inl>(this->v());
      return inl0(a);
    } else {
      const auto &[b] = std::get<Inr>(this->v());
      return inr0(b);
    }
  }

  template <typename T1, typename F, typename G>
  T1 sum_rec(F &&inl0, G &&inr0) const {
    return this->template sum_rect<T1>(inl0, inr0);
  }
};

template <typename A, typename E> struct Result {
  // TYPES
  struct Ok {
    A a0;
  };

  struct Error {
    E a0;
  };

  using variant_t = std::variant<Ok, Error>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Result() {}

  explicit Result(Ok _v) : v_(std::move(_v)) {}

  explicit Result(Error _v) : v_(std::move(_v)) {}

  template <typename U0, typename U1>
  Result(const Result<U0, U1> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Result<U0, U1>::Ok>(_other.v())) {
            const auto &[a0] =
                std::get<typename Result<U0, U1>::Ok>(_other.v());
            return Ok{[&]() -> A {
              if constexpr (crane_convertible<A, const U0 &>) {
                return crane_convert<A>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0] =
                std::get<typename Result<U0, U1>::Error>(_other.v());
            return Error{[&]() -> E {
              if constexpr (crane_convertible<E, const U1 &>) {
                return crane_convert<E>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          }
        }()) {}

  static Result<A, E> ok(A a0) { return Result<A, E>(Ok{std::move(a0)}); }

  static Result<A, E> error(E a0) { return Result<A, E>(Error{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename T1, typename F, typename G>
    requires std::is_invocable_r_v<T1, F &, const A &> &&
             std::is_invocable_r_v<T1, G &, const E &>
  T1 result_rect(F &&ok, G &&error) const {
    if (std::holds_alternative<Ok>(this->v())) {
      const auto &[a] = std::get<Ok>(this->v());
      return ok(a);
    } else {
      const auto &[e] = std::get<Error>(this->v());
      return error(e);
    }
  }

  template <typename T1, typename F, typename G>
  T1 result_rec(F &&ok, G &&error) const {
    return this->template result_rect<T1>(ok, error);
  }
};

template <typename A, typename B, typename P, typename F>
P prod_rect(F &&pair, const std::pair<A, B> &p) {
  const auto &[a, b] = p;
  return pair(a, b);
}

template <typename A, typename B, typename P, typename F>
P prod_rec(F &&pair, const std::pair<A, B> &p) {
  return prod_rect<A, B, P>(pair, p);
}

template <typename A, typename B, typename C, typename F>
  requires std::is_invocable_r_v<C, F &, std::pair<A, B>>
C curry(F &&f, const A &x, const B &y) {
  return f(std::make_pair(x, y));
}

template <typename A, typename B, typename C, typename F>
C uncurry(F &&f, const std::pair<A, B> &p) {
  return prod_rect<A, B, C>(f, p);
}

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
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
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
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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

  template <typename T1, typename F> T1 list_rect(T1 nil0, F &&cons0) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_list_rect {
      A a;
      std::shared_ptr<List<A>> l0;
    };

    using _frame = std::variant<_call, _after_list_rect>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = nil0;
        } else {
          const auto &[a, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_list_rect{a, l0});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [a, l0] = std::move(std::get<_after_list_rect>(_popped));
        _stack.pop_back();
        _result = cons0(a, *l0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1, typename F> T1 list_rec(T1 nil0, F &&cons0) const {
    return this->template list_rect<T1>(std::move(nil0), cons0);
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

template <typename P> P comparison_rect(P eq, P lt, P gt, Comparison c) {
  switch (c) {
  case Comparison::EQ: {
    return eq;
  }
  case Comparison::LT: {
    return lt;
  }
  case Comparison::GT: {
    return gt;
  }
  default:
    std::unreachable();
  }
}

template <typename P> P comparison_rec(P eq, P lt, P gt, Comparison c) {
  return comparison_rect<P>(std::move(eq), std::move(lt), std::move(gt), c);
}

Comparison CompOpp(Comparison r);
/// For having clean interfaces after extraction, `CompareSpec` is declared in
/// Prop. For some situations, it is nonetheless useful to have a version in
/// Type. Interestingly, these two versions are equivalent.
enum class CompareSpecT { COMPEQT, COMPLTT, COMPGTT };

template <typename P>
P CompareSpecT_rect(const P &compEqT, const P &compLtT, const P &compGtT,
                    Comparison, CompareSpecT c0) {
  switch (c0) {
  case CompareSpecT::COMPEQT: {
    return compEqT;
  }
  case CompareSpecT::COMPLTT: {
    return compLtT;
  }
  case CompareSpecT::COMPGTT: {
    return compGtT;
  }
  default:
    std::unreachable();
  }
}

template <typename P>
P CompareSpecT_rec(const P &compEqT, const P &compLtT, const P &compGtT,
                   Comparison _x, CompareSpecT c0) {
  return CompareSpecT_rect<P>(compEqT, compLtT, compGtT, _x, c0);
}

CompareSpecT CompareSpec2Type(Comparison c);
template <typename A = void> using CompSpecT = CompareSpecT;

template <typename A>
CompSpecT<A> CompSpec2Type(const A &, const A &, Comparison x) {
  return CompareSpec2Type(x);
}

/// Identity type.
using ID = crane::fn<crane::obj(crane::obj)>;

template <typename A> A id(A x) { return x; }
} // namespace Datatypes
