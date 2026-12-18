#pragma once
/// @file
/// A pattern lambda handed to another instance's method inside an instance's
/// method, as Vellvm's `TFunctor_phi` does: the lambda maps pairs of the input
/// element type to pairs of the output one, and its binder must be typed by the
/// input.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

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

template <typename I, typename T>
concept Endo = requires {
  { I::endo(std::declval<T>()) } -> std::convertible_to<T>;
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

struct PatternLambdaThroughInstance {
  template <typename EndoI, typename T>
    requires Endo<EndoI, T>
  static T endo(const T &x) {
    return EndoI::endo(x);
  }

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

  template <typename T> struct exp {
    // DATA
    T a0;

    // ACCESSORS
    exp<T> clone() const { return {a0}; }

    template <typename U>
      requires crane_convertible<U, const T &>
    operator exp<U>() const {
      return {[&]() -> U {
        if constexpr (crane_convertible<U, const T &>) {
          return crane_convert<U>(a0);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static exp<T> lit(T a0) { return {std::move(a0)}; }

    template <typename T1, typename F> T1 exp_rec(F &&lit) const {
      return this->template exp_rect<T1>(lit);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const T &>
    T1 exp_rect(F &&lit) const {
      const auto &[t] = *this;
      return lit(t);
    }
  };

  struct TFunctor_exp {
    template <typename A0> using T = exp<A0>;

    template <typename A0, typename A1>
    static exp<A1> tfmap(crane::fn<A1(A0)> f, exp<A0> e) {
      auto &[x] = e;
      return exp<A1>::lit(f(std::move(x)));
    }
  };

  static_assert(TFunctor<TFunctor_exp>);

  template <typename T> struct phi {
    // DATA
    T a0;
    List<std::pair<uint64_t, exp<T>>> a1;

    // ACCESSORS
    phi<T> clone() const { return {a0, a1}; }

    template <typename U>
      requires crane_convertible<U, const T &>
    operator phi<U>() const {
      return {[&]() -> U {
                if constexpr (crane_convertible<U, const T &>) {
                  return crane_convert<U>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              crane_convert<List<std::pair<uint64_t, exp<U>>>>(a1)};
    }

    // CREATORS
    static phi<T> phi0(T a0, List<std::pair<uint64_t, exp<T>>> a1) {
      return {std::move(a0), std::move(a1)};
    }
  };

  template <typename T, typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const T &,
                                   const List<std::pair<uint64_t, exp<T>>> &>
  static P phi_rect(F &&phi0, const phi<T> &p) {
    const auto &[t, l] = p;
    return phi0(t, l);
  }

  template <typename T, typename P, typename F>
  static P phi_rec(F &&phi0, const phi<T> &p) {
    return phi_rect<T, P>(phi0, p);
  }

  template <typename EndoI, TFunctor TFunctorI>
    requires Endo<EndoI, uint64_t>
  struct TFunctor_phi {
    template <typename A0> using T = phi<A0>;

    template <typename A0, typename A1>
    static phi<A1> tfmap(crane::fn<A1(A0)> f, phi<A0> pat) {
      auto &[t, args] = pat;
      return phi<A1>::phi0(
          f(std::move(t)),
          TFunctor_list::template tfmap<std::pair<uint64_t, exp<A0>>,
                                        std::pair<uint64_t, exp<A1>>>(
              [=](const std::pair<uint64_t, exp<A0>> &pat0) {
                const auto &[id, e] = pat0;
                return std::make_pair(EndoI::endo(id),
                                      TFunctorI::template tfmap<A0, A1>(f, e));
              },
              std::move(args)));
    }
  };

  struct Endo_nat {
    static constexpr uint64_t endo(uint64_t x) { return x + 1; }
  };

  static_assert(Endo<Endo_nat, uint64_t>);
  static inline const phi<uint64_t> p0 = phi<uint64_t>::phi0(
      1, List<std::pair<uint64_t, exp<uint64_t>>>::cons(
             std::make_pair(UINT64_C(2), exp<uint64_t>::lit(3)),
             List<std::pair<uint64_t, exp<uint64_t>>>::cons(
                 std::make_pair(UINT64_C(4), exp<uint64_t>::lit(5)),
                 List<std::pair<uint64_t, exp<uint64_t>>>::nil())));
  static inline const phi<bool> p1 =
      TFunctor_phi<Endo_nat, TFunctor_exp>::template tfmap<uint64_t, bool>(
          [](uint64_t n) { return n == 3; },
          p0);
  static inline const uint64_t result = []() {
    const auto &_sv = p1;
    const auto &[b, args] = _sv;
    return (b ? UINT64_C(100) : UINT64_C(0)) +
           args.template fold_left<uint64_t>(
               [](uint64_t acc, const std::pair<uint64_t, exp<bool>> &pat) {
                 const auto &[id, e] = pat;
                 const auto &[x] = e;
                 return acc + id + (x ? UINT64_C(10) : UINT64_C(0));
               },
               UINT64_C(0));
  }();
};
