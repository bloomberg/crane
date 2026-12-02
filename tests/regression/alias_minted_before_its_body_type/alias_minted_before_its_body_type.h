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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a), nullptr);
        List<T1> &_node =
            _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

/// A synthesised carrier alias whose body names a type defined later.
///
/// Alias templates were collected into the file's prologue, immediately after
/// the forward struct declarations. That is sound for a body naming top-level
/// class templates, which can be forward-declared. boxed is emitted as an {e
/// alias template}, and C++ has no syntax for forward-declaring one, so there
/// was nothing the prologue could have declared:
///
/// template \<typename _CraneTcArg\> using *crane_carrier_tc*... =
/// List\<boxed\<_CraneTcArg\>\>; // early ... template \<typename t\> using
/// boxed = std::pair\<Nat, Exp\<t\>\>;
///
/// boxed is deliberately not higher-kinded. A `Set -> Set` parameter is emitted
/// as a plain `typename` against a use that wants `template <typename> class`,
/// which is a separate live defect; a test that fails for two unrelated reasons
/// cannot say which one a change broke.
///
/// Reduced by the Vellvm session from that development's four errors of this
/// shape. The obstruction there is a {e nested member template} rather than an
/// alias template -- `List::list`, a member of the struct a module became --
/// which cannot be forward-declared for a different reason. So this test
/// exercises the argument the fix rests on, that an alias placed in front of
/// the element that minted it is after everything that element names, and not
/// the particular form of the obstruction.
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

  template <typename CraneU>
  Exp(const Exp<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Exp<CraneU>::E_leaf>(_other.v())) {
            const auto &[a0] =
                std::get<typename Exp<CraneU>::E_leaf>(_other.v());
            return E_leaf{[&]() -> t {
              if constexpr (crane_convertible<t, const CraneU &>) {
                return crane_convert<t>(a0);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
          } else {
            const auto &[a0, a1] =
                std::get<typename Exp<CraneU>::E_node>(_other.v());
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

  template <typename A, typename F0>
    requires std::is_invocable_r_v<A, F0 &, const t &>
  Exp<A> exp_map(F0 &&f) const {
    const Exp<t> *_self = this;

    // Explicit stack for the non-tail recursion of exp_map.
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
        auto &&_sv = *_self;
        if (std::holds_alternative<typename Exp<t>::E_leaf>(_sv.v())) {
          const auto &[x] = std::get<typename Exp<t>::E_leaf>(_sv.v());
          _result = Exp<A>::e_leaf(f(x));
        } else {
          const auto &[l, r] = std::get<typename Exp<t>::E_node>(_sv.v());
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

template <TFunctor TFunctorI, typename U, typename V, typename F0>
typename TFunctorI::template T<V> tfmap(F0 &&x,
                                        typename TFunctorI::template T<U> x0) {
  return TFunctorI::template tfmap<U, V>(x, std::move(x0));
}

struct TFunctor_exp {
  template <typename CraneA0> using T = Exp<CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static Exp<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> a0, Exp<CraneA0> a1) {
    return a1.template exp_map<CraneA1>(std::move(a0));
  }
};

static_assert(TFunctor<TFunctor_exp>);
template <typename T> using boxed = std::pair<Nat, Exp<T>>;

template <typename U, typename V, typename F0>
boxed<V> bump(F0 &&f, std::pair<Nat, Exp<U>> p) {
  auto [n, e] = std::move(p);
  return std::make_pair(std::move(n),
                        TFunctor_exp::template tfmap<U, V>(f, std::move(e)));
}

struct TFunctor_boxedlist {
  template <typename CraneA0> using T = List<boxed<CraneA0>>;

  template <typename CraneA0, typename CraneA1>
  static List<boxed<CraneA1>> tfmap(crane::fn<CraneA1(CraneA0)> f,
                                    List<boxed<CraneA0>> l) {
    return l.template map<boxed<CraneA1>>(
        [=, f = std::move(f)](boxed<CraneA0> _x0) -> boxed<CraneA1> {
          return bump<CraneA0, CraneA1>(std::move(f), _x0);
        });
  }
};

static_assert(TFunctor<TFunctor_boxedlist>);

template <typename F0>
List<boxed<bool>> use_boxedlist(F0 &&f,
                                const List<std::pair<Nat, Exp<Nat>>> &l) {
  return TFunctor_boxedlist::template tfmap<Nat, bool>(f, l);
}
