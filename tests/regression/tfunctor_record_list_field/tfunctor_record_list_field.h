#pragma once
/// @file
/// Crane bug: inside an instance `TFunctor bundle`, the inner `tfmap` over a
/// `list operand` field is instantiated at the *enclosing* instance's carrier.
///
/// Observed (e0242d8ea), in `TFunctor_bundle`: return bundle\<std::any\>{b.tag,
/// tfmap\<bundle\<std::any\>, std::any, std::any\>( []() { return [](...,
/// List\<operand\<std::any\>\> _x1) -\> List\<operand\<std::any\>\> {...}; }(),
/// std::move(f), b.ops)}; The carrier of this `tfmap` is
/// `fun T => list (operand T)` (`TFunctor_list'` at `F := operand`), i.e.
/// `List<operand<std::any>>`, not `bundle<std::any>`. Diagnostic: error: no
/// matching function for call to 'tfmap' note: no known conversion from 'const
/// List\<operand\<std::any\>\>' to 'bundle\<std::any\>' for 3rd argument.
///
/// Reduced from Vellvm, `Syntax/Traversal.v:655` `TFunctor_operand_bundle`
/// (`mk_operand_bundle (ob_tag ob) (tfmap f (ob_ops ob))`); in Vellvm the same
/// call is `tfmap<operand_bundle<std::any>, std::any, std::any>`, and the inner
/// lambda's list type is spelled `List::list<Operand<std::any><std::any>>`,
/// which is also where Vellvm's 85 parse errors on e0242d8ea start
/// (`vellvm_bench.cpp:8018`). 48 `tfmap` errors in Vellvm.

#include "crane_fn.h"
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

  bool eqb(const Nat &m) const {
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[n_] = *s;
      if (std::holds_alternative<O>(cur_m->v())) {
        return false;
      }
      const auto &[m_] = std::get<S>(cur_m->v());
      cur = n_.get();
      cur_m = m_.get();
    }
    if (std::holds_alternative<O>(cur_m->v())) {
      return true;
    }
    return false;
  }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (const auto *s = std::get_if<S>(&cur->v())) {
      const auto &[p] = *s;
      auto _cell = S(nullptr);
      Nat &_node = _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                          : _root.emplace(std::move(_cell));
      _write = &std::get<S>(_node.v_mut()).a0;
      cur = p.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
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

struct TfunctorRecordListField {
  template <TFunctor TFunctorI, typename U, typename V, typename F>
  static typename TFunctorI::template T<V>
  tfmap(F &&f, typename TFunctorI::template T<U> x) {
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

  template <TFunctor TFunctorI> struct TFunctor_list_ {
    template <typename A0> using T = List<typename TFunctorI::template T<A0>>;

    template <typename A0, typename A1>
    static List<typename TFunctorI::template T<A1>>
    tfmap(crane::fn<A1(A0)> f, List<typename TFunctorI::template T<A0>> a0) {
      return a0.template map<typename TFunctorI::template T<A1>>(
          [=, f = std::move(f)](typename TFunctorI::template T<A0> a1) {
            return TFunctorI::template tfmap<A0, A1>(f, std::move(a1));
          });
    }
  };

  template <typename T> struct operand {
    // DATA
    T t;

    // ACCESSORS
    operand<T> clone() const { return {t}; }

    template <typename U>
      requires crane_convertible<U, const T &>
    operator operand<U>() const {
      return {[&]() -> U {
        if constexpr (crane_convertible<U, const T &>) {
          return crane_convert<U>(t);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static operand<T> op(T t) { return {std::move(t)}; }
  };

  template <typename T> struct bundle {
    Nat tag;
    List<operand<T>> ops;

    // ACCESSORS
    template <typename U>
      requires crane_convertible<U, const T &>
    operator bundle<U>() const {
      return {tag, crane_convert<List<operand<U>>>(ops)};
    }
  };

  struct TFunctor_operand {
    template <typename A0> using T = operand<A0>;

    template <typename A0, typename A1>
    static operand<A1> tfmap(crane::fn<A1(A0)> f, operand<A0> o) {
      auto &[t] = o;
      return operand<A1>::op(f(std::move(t)));
    }
  };

  static_assert(TFunctor<TFunctor_operand>);

  struct TFunctor_bundle {
    template <typename A0> using T = bundle<A0>;

    template <typename A0, typename A1>
    static bundle<A1> tfmap(crane::fn<A1(A0)> f, bundle<A0> b) {
      return bundle<A1>{
          b.tag, TFunctor_list_<TFunctor_operand>::template tfmap<A0, A1>(
                     std::move(f), b.ops)};
    }
  };

  static_assert(TFunctor<TFunctor_bundle>);
  static inline const bundle<Nat> b0 = bundle<Nat>{
      Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))))),
      List<operand<Nat>>::cons(
          operand<Nat>::op(Nat::s(Nat::o())),
          List<operand<Nat>>::cons(operand<Nat>::op(Nat::s(Nat::s(Nat::o()))),
                                   List<operand<Nat>>::nil()))};
  static inline const bundle<Nat> b1 =
      TFunctor_bundle::template tfmap<Nat, Nat>(
          [](const Nat &x) { return Nat::s(x); },
          b0);
  static inline const Nat total =
      b1.ops.template fold_left<Nat>(
          [](const Nat &acc, const operand<Nat> &o) {
            const auto &[n] = o;
            return acc.add(n);
          },
          Nat::o());
  static inline const bool is_five =
      total.eqb(Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o()))))));
};
