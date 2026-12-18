#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct Nat;
template <typename A> struct List;
template <typename T, typename Body> struct modul;

struct HkCarrierAliasAppliedAsType {
  static modul<Nat, List<Nat>> run(const modul<Nat, List<Nat>> &m);
};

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
typename TFunctorI::template T<V> tfmap(F &&f,
                                        typename TFunctorI::template T<U> x) {
  return TFunctorI::template tfmap<U, V>(f, std::move(x));
}

struct TFunctor_list {
  template <typename A0> using T = List<A0>;

  template <typename A0, typename A1>
  static List<A1> tfmap(crane::fn<A1(A0)> a0, List<A0> a1) {
    return a1.template map<A1>(std::move(a0));
  }
};

static_assert(TFunctor<TFunctor_list>);

template <TFunctor TFunctorI> struct TFunctor_list_of {
  template <typename A0> using T = List<typename TFunctorI::template T<A0>>;

  template <typename A0, typename A1>
  static List<typename TFunctorI::template T<A1>>
  tfmap(crane::fn<A1(A0)> f, List<typename TFunctorI::template T<A0>> l) {
    return l.template map<typename TFunctorI::template T<A1>>(
        [=, f = std::move(f)](typename TFunctorI::template T<A0> a0) {
          return TFunctorI::template tfmap<A0, A1>(f, std::move(a0));
        });
  }
};

template <typename T, typename Body> struct two {
  T t_head;
  Body t_body;

  // ACCESSORS
  template <typename U0, typename U1>
    requires crane_convertible<U0, const T &> &&
             crane_convertible<U1, const Body &>
  operator two<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const T &>) {
                return crane_convert<U0>(t_head);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const Body &>) {
                return crane_convert<U1>(t_body);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }
};

template <TFunctor TFunctorI> struct TFunctor_two {
  template <typename A0> using T = two<A0, typename TFunctorI::template T<A0>>;

  template <typename A0, typename A1>
  static two<A1, typename TFunctorI::template T<A1>>
  tfmap(crane::fn<A1(A0)> f, two<A0, typename TFunctorI::template T<A0>> p) {
    return two<A1, typename TFunctorI::template T<A1>>{
        f(p.t_head), TFunctorI::template tfmap<A0, A1>(f, p.t_body)};
  }
};

template <typename T, typename Body> struct modul {
  List<two<T, Body>> m_items;

  // ACCESSORS
  template <typename U0, typename U1>
    requires crane_convertible<U0, const T &> &&
             crane_convertible<U1, const Body &>
  operator modul<U0, U1>() const {
    return {crane_convert<List<two<U0, U1>>>(m_items)};
  }
};

template <TFunctor TFunctorI, TFunctor TFunctorI0> struct TFunctor_modul {
  template <typename A0>
  using T = modul<A0, typename TFunctorI::template T<A0>>;

  template <typename A0, typename A1>
  static modul<A1, typename TFunctorI::template T<A1>>
  tfmap(crane::fn<A1(A0)> f, modul<A0, typename TFunctorI::template T<A0>> m) {
    return modul<A1, typename TFunctorI::template T<A1>>{
        TFunctor_list_of<TFunctorI0>::template tfmap<A0, A1>(
            std::move(f), std::move(m).m_items)};
  }
};
