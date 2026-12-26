#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <stdexcept>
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
};

/// `HktNullaryMethodTyarg::emptyc` takes no value argument, so its element type
/// is not deducible and must be passed explicitly. The generic body omits it:
///
/// return sizec\<_tcI0\>(addc\<_tcI0\>(x, addc\<_tcI0\>(y,
/// emptyc\<_tcI0\>())));
///
/// error: no matching function for call to 'emptyc' (the wrapper is declared
/// template \<Coll _tcI0, typename T2\>).
template <typename I>
concept Coll = requires {
  typename I::template C<crane::obj>;
  {
    I::template emptyc<crane::obj>()
  } -> std::convertible_to<typename I::template C<crane::obj>>;
  {
    I::template addc<crane::obj>(
        std::declval<crane::obj>(),
        std::declval<typename I::template C<crane::obj>>())
  } -> std::convertible_to<typename I::template C<crane::obj>>;
  {
    I::template sizec<crane::obj>(
        std::declval<typename I::template C<crane::obj>>())
  } -> std::convertible_to<Nat>;
};

struct HktNullaryMethodTyarg {
  template <Coll CollI, typename A>
  static typename CollI::template C<A> emptyc() {
    return CollI::template emptyc<A>();
  }

  template <Coll CollI, typename A>
  static typename CollI::template C<A> addc(const A &x,
                                            typename CollI::template C<A> x0) {
    return CollI::template addc<A>(x, std::move(x0));
  }

  template <Coll CollI, typename A>
  static Nat sizec(typename CollI::template C<A> x) {
    return CollI::template sizec<A>(std::move(x));
  }

  template <typename A> static Nat llen(const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return Nat::o();
    }
    const auto &[_, r] = std::get<typename List<A>::Cons>(l.v());
    return Nat::s(llen<A>(*r));
  }

  struct LC {
    template <typename A0> using C = List<A0>;

    template <typename A0> static List<A0> emptyc() { return List<A0>::nil(); }

    template <typename A0> static List<A0> addc(A0 x, List<A0> l) {
      return List<A0>::cons(std::move(x), std::move(l));
    }

    template <typename A0> static Nat sizec(List<A0> a0) {
      return llen<A0>(a0);
    }
  };

  static_assert(Coll<LC>);

  template <Coll CollI, typename A> static Nat two(const A &x, const A &y) {
    return CollI::template sizec<A>(CollI::template addc<A>(
        x, CollI::template addc<A>(y, CollI::template emptyc<A>())));
  }

  static inline const Nat run =
      two<LC, Nat>(Nat::s(Nat::o()), Nat::s(Nat::s(Nat::o())));
};
