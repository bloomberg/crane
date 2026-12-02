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
/// List\<operand\<std::any\>\>' to 'bundle\<std::any\>' for 3rd argument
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

  bool eqb(const Nat &m) const {
    // Tail recursion as a loop.
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[n_] = std::get<Nat::S>(_sv.v());
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return false;
        } else {
          const auto &[m_] = std::get<Nat::S>(cur_m->v());
          cur = n_.get();
          cur_m = m_.get();
        }
      }
    }
  }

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
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }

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
  template <TFunctor TFunctorI, typename U, typename V, typename F0>
  static typename TFunctorI::template T<V>
  tfmap(F0 &&f, typename TFunctorI::template T<U> x) {
    return TFunctorI::template tfmap<U, V>(f, std::move(x));
  }

  struct TFunctor_list {
    template <typename CraneA0> using T = List<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static List<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> a0,
                               List<CraneA0> a1) {
      return a1.template map<CraneA1>(std::move(a0));
    }
  };

  static_assert(TFunctor<TFunctor_list>);

  template <TFunctor TFunctorI> struct TFunctor_list_ {
    template <typename CraneA0>
    using T = List<typename TFunctorI::template T<CraneA0>>;

    template <typename CraneA0, typename CraneA1>
    static List<typename TFunctorI::template T<CraneA1>>
    tfmap(crane::fn<CraneA1(CraneA0)> f,
          List<typename TFunctorI::template T<CraneA0>> a0) {
      return a0.template map<typename TFunctorI::template T<CraneA1>>([
          =, f = std::move(f)](typename TFunctorI::template T<CraneA0> a1) {
        return TFunctorI::template tfmap<CraneA0, CraneA1>(f, std::move(a1));
      });
    }
  };

  template <typename T> struct operand {
    // DATA
    T t;

    // ACCESSORS
    operand<T> clone() const { return {t}; }

    template <typename CraneU> operator operand<CraneU>() const {
      return {[&]() -> CraneU {
        if constexpr (crane_convertible<CraneU, const T &>) {
          return crane_convert<CraneU>(t);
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
    template <typename CraneU> operator bundle<CraneU>() const {
      return {tag, crane_convert<List<operand<CraneU>>>(ops)};
    }
  };

  struct TFunctor_operand {
    template <typename CraneA0> using T = operand<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static operand<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f,
                                  operand<CraneA0> o) {
      auto &[t] = o;
      return operand<CraneA1>::op(f(std::move(t)));
    }
  };

  static_assert(TFunctor<TFunctor_operand>);

  struct TFunctor_bundle {
    template <typename CraneA0> using T = bundle<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static bundle<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f,
                                 bundle<CraneA0> b) {
      return bundle<CraneA1>{
          b.tag,
          TFunctor_list_<TFunctor_operand>::template tfmap<CraneA0, CraneA1>(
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
