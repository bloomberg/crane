#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// `nat` is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in `nat` can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`.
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
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

/// A higher-kinded carrier whose traversed type sits inside a {e pair}.
///
/// `dict_carrier_type_args` recovers the carrier by abstracting the
/// dictionary's codomain over the type the traversal varies in, and found that
/// type by descending the {e leading} argument of each application. That
/// conflates two questions -- how far to descend, and which argument the
/// composition is applied in -- which coincide only while every constructor in
/// the chain takes one argument. A pair separates them: the descent takes the
/// first component and abstracts over `option nat`, giving a carrier of the
/// right shape varying in the wrong place.
///
/// Deliberately none of the three contexts that produced the neighbouring
/// carrier defects: no mixed-class dictionary list, no `List.map` lambda over
/// an erased binder, no dictionary reached through a class constraint. What is
/// left is the pair.
///
/// The first component is an `option` rather than a bare `nat` so the defect is
/// observable. A wrong carrier is usually latent: every Crane-owned type has an
/// element-wise converting constructor that absorbs the difference through
/// `std::any`. `std::optional` has none, so the mismatch is an error rather
/// than a silently wrong instantiation.
template <typename t> struct Exp {
  // TYPES
  struct E_leaf {
    t a0;
  };

  struct E_node {
    std::shared_ptr<Exp<t>> a0;
    std::shared_ptr<Exp<t>> a1;
  };

  using variant_t = std::variant<E_leaf, E_node>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Exp() {}

  explicit Exp(E_leaf _v) : v_(std::move(_v)) {}

  explicit Exp(E_node _v) : v_(std::move(_v)) {}

  template <typename U>
    requires crane_convertible<t, const U &>
  Exp(const Exp<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Exp<U>::E_leaf>(_other.v())) {
            const auto &[a0] = std::get<typename Exp<U>::E_leaf>(_other.v());
            return E_leaf{[&]() -> t {
              if constexpr (crane_convertible<t, const U &>) {
                return crane_convert<t>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0, a1] =
                std::get<typename Exp<U>::E_node>(_other.v());
            return E_node{
                a0 ? std::make_shared<Exp<t>>(crane_convert<Exp<t>>(*a0))
                   : nullptr,
                a1 ? std::make_shared<Exp<t>>(crane_convert<Exp<t>>(*a1))
                   : nullptr};
          }
        }()) {}

  static Exp<t> e_leaf(t a0) { return Exp<t>(E_leaf{std::move(a0)}); }

  static Exp<t> e_node(crane::shared_child_slot<Exp<t>> a0,
                       crane::shared_child_slot<Exp<t>> a1) {
    return Exp<t>(E_node{a0.take(), a1.take()});
  }

  // MANIPULATORS
  ~Exp() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    if (std::holds_alternative<E_leaf>(v_mut())) {
      return;
    }
    if (auto *_alt = std::get_if<E_node>(&v_mut())) {
      if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
            (_alt->a1 && _alt->a1.use_count() == 1))) {
        return;
      }
    }
    crane::small_vector<std::shared_ptr<Exp<t>>> _stack = {};
    auto _drain = [&](variant_t &_v) {
      if (auto *_alt = std::get_if<E_node>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          _stack.push_back(std::move(_alt->a0));
        }
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          _stack.push_back(std::move(_alt->a1));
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

  Exp(const Exp &) = default;
  Exp &operator=(const Exp &) = default;
  Exp(Exp &&) = default;
  Exp &operator=(Exp &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, const t &>
  Exp<A> exp_map(F &&f) const {
    const Exp<t> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const Exp<t> *_self;
    };

    struct _after_first_exp_map {
      const Exp<t> *r;
    };

    struct _after_second_exp_map {
      Exp<A> exp_map_result;
    };

    using _frame =
        std::variant<_call, _after_first_exp_map, _after_second_exp_map>;
    Exp<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<E_leaf>(_self->v())) {
          const auto &[x] = std::get<E_leaf>(_self->v());
          _result = Exp<A>::e_leaf(f(x));
        } else {
          const auto &[l, r] = std::get<E_node>(_self->v());
          _stack.emplace_back(_after_first_exp_map{r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_exp_map>(_popped)) {
        auto [r_ptr] = std::move(std::get<_after_first_exp_map>(_popped));
        _stack.pop_back();
        const Exp<t> &r = *r_ptr;
        _stack.emplace_back(_after_second_exp_map{std::move(_result)});
        _stack.emplace_back(_call{r_ptr});
      } else {
        auto [exp_map_result] =
            std::move(std::get<_after_second_exp_map>(_popped));
        _stack.pop_back();
        _result = Exp<A>::e_node(std::move(exp_map_result), std::move(_result));
      }
    }
    return _result;
  }
};

template <typename I>
concept TFunctor = requires {
  typename I::template T<crane::obj>;
  {
    I::template tfmap<crane::obj, crane::obj>(
        std::declval<crane::fn<crane::obj(crane::obj)>>(),
        std::declval<typename I::template T<crane::obj>>())
  } -> std::convertible_to<typename I::template T<crane::obj>>;
};

template <TFunctor TFunctorI, typename U, typename V, typename F>
typename TFunctorI::template T<V> tfmap(F &&x,
                                        typename TFunctorI::template T<U> x0) {
  return TFunctorI::template tfmap<U, V>(x, std::move(x0));
}

/// The traversed type under a pair.
struct TFunctor_tagged {
  template <typename A0> using T = List<std::pair<std::optional<Nat>, Exp<A0>>>;

  template <typename A0, typename A1>
  static List<std::pair<std::optional<Nat>, Exp<A1>>>
  tfmap(crane::fn<A1(A0)> f, List<std::pair<std::optional<Nat>, Exp<A0>>> l) {
    return l.template map<std::pair<std::optional<Nat>, Exp<A1>>>(
        [=, f = std::move(f)](const std::pair<std::optional<Nat>, Exp<A0>> &p) {
          return std::make_pair(p.first, p.second.template exp_map<A1>(f));
        });
  }
};

static_assert(TFunctor<TFunctor_tagged>);

template <typename t> struct blk {
  Nat b_id;
  List<std::pair<std::optional<Nat>, Exp<t>>> b_code;

  // ACCESSORS
  template <typename U>
    requires crane_convertible<U, const t &>
  operator blk<U>() const {
    return {b_id,
            crane_convert<List<std::pair<std::optional<Nat>, Exp<U>>>>(b_code)};
  }
};

struct TFunctor_blk {
  template <typename A0> using T = blk<A0>;

  template <typename A0, typename A1>
  static blk<A1> tfmap(crane::fn<A1(A0)> f, blk<A0> b) {
    return blk<A1>{
        b.b_id,
        TFunctor_tagged::template tfmap<A0, A1>(std::move(f), b.b_code)};
  }
};

static_assert(TFunctor<TFunctor_blk>);

template <typename F> blk<bool> use_blk(F &&f, const blk<Nat> &b) {
  return TFunctor_blk::template tfmap<Nat, bool>(f, b);
}
