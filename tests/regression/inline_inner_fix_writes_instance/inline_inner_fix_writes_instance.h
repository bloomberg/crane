#pragma once
/// @file
/// A `let`-bound inner `fix` that calls the {e enclosing} `Fixpoint` cannot be
/// lifted to a top-level helper --- the call would have nothing to name --- so
/// it stays inline as a lambda. Its type is therefore written by a different
/// path from the lifted one's, and this pins that path down: every occurrence
/// of the enclosing class instance must still be spelled through to its field,
/// `typename _tcI0::IPTR::iptr` and not the instance `typename _tcI0::IPTR`.
///
/// Written as a candidate reduction of Vellvm h:40291 and {e it does not
/// reproduce it} --- the inline path is correct here. Kept as the guard that
/// says so, because it is the immediate neighbour of
/// `tests/regression/lifted_inner_fix_drops_class_param`: the two differ only
/// in whether the inner `fix` mentions the enclosing `Fixpoint`, that one
/// choice decides lifted against inline, and only the lifted side was ever
/// broken. Whatever h:40291 turns out to be, it is not this.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

using iptr = crane::obj;
using ptr = crane::obj;
template <typename I>
concept IPtr = requires {
  typename I::iptr;
} && (requires {
  {
    I::zero_iptr()
  }
  -> std::convertible_to<typename I::iptr>;
} || requires {
  {
    I::zero_iptr
  }
  -> std::convertible_to<typename I::iptr>;
});
template <typename I>
concept Ptr = requires {
  typename I::ptr;
} && (requires {
  {
    I::zero_ptr()
  }
  -> std::convertible_to<typename I::ptr>;
} || requires {
  {
    I::zero_ptr
  }
  -> std::convertible_to<typename I::ptr>;
});
/// Both fields are themselves instances, as `Params` is in Vellvm.
template <typename I>
concept Params = requires {
  typename I::PTR;
  typename I::IPTR;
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
};

template <typename ptr, typename iptr> using dv = std::pair<ptr, iptr>;
/// The monad the inner `fix` returns into, a plain inductive as Vellvm's `EOU`
/// is --- the class-typed part of the return type is `dv`, not the carrier.
template <typename A> using EOU = std::optional<A>;

template <typename A> EOU<A> eou_ret(const A &a) {
  return std::make_optional<A>(a);
}

template <Params ParamsI>
EOU<dv<typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr>>
collect(const Nat &n, const List<std::pair<typename ParamsI::PTR::ptr,
                                           typename ParamsI::IPTR::iptr>> &xs) {
  crane::fn<
      std::optional<List<
          std::pair<typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr>>>(
          std::optional<Nat>, Nat,
          List<std::pair<typename ParamsI::PTR::ptr,
                         typename ParamsI::IPTR::iptr>>)> go_all =
      [](std::optional<Nat> pad, const Nat &x,
         const List<std::pair<typename ParamsI::PTR::ptr,
                              typename ParamsI::IPTR::iptr>> &x0) {
        auto go_impl = [&](
            auto &_self_go, const Nat &m,
            const List<std::pair<typename ParamsI::PTR::ptr,
                                 typename ParamsI::IPTR::iptr>> &ys)
            -> std::optional<List<std::pair<typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr>>> {
          if (std::holds_alternative<
                  typename List<std::pair<typename ParamsI::PTR::ptr,
                                          typename ParamsI::IPTR::iptr>>::Nil>(
                  ys.v())) {
            return eou_ret<List<
                dv<typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr>>>(
                List<dv<typename ParamsI::PTR::ptr,
                        typename ParamsI::IPTR::iptr>>::nil());
          } else {
            const auto &[_, ys_] = std::get<
                typename List<std::pair<typename ParamsI::PTR::ptr,
                                        typename ParamsI::IPTR::iptr>>::Cons>(
                ys.v());
            auto _cs = collect<ParamsI>(m, *ys_);
            if (_cs.has_value()) {
              const std::pair<typename ParamsI::PTR::ptr,
                              typename ParamsI::IPTR::iptr> &z = *_cs;
              auto _cs1 = _self_go(_self_go, m, *ys_);
              if (_cs1.has_value()) {
                const List<std::pair<typename ParamsI::PTR::ptr,
                                     typename ParamsI::IPTR::iptr>> &rest =
                    *_cs1;
                return eou_ret<List<dv<typename ParamsI::PTR::ptr,
                                       typename ParamsI::IPTR::iptr>>>(
                    List<dv<typename ParamsI::PTR::ptr,
                            typename ParamsI::IPTR::iptr>>::cons(z, rest));
              }
              if (pad.has_value()) {
                return std::optional<List<std::pair<
                    typename ParamsI::PTR::ptr,
                    typename ParamsI::IPTR::iptr>>>();
              }
              return std::optional<
                  List<std::pair<typename ParamsI::PTR::ptr,
                                 typename ParamsI::IPTR::iptr>>>();
            }
            return std::optional<List<std::pair<typename ParamsI::PTR::ptr,
                                                typename ParamsI::IPTR::iptr>>>();
          }
        };
        auto go = [&](const Nat &m,
                      const List<std::pair<typename ParamsI::PTR::ptr,
                                           typename ParamsI::IPTR::iptr>> &ys)
            -> std::optional<List<std::pair<typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr>>> {
          return go_impl(go_impl, m, ys);
        };
        return go(x, x0);
      };
  if (std::holds_alternative<
          typename List<std::pair<typename ParamsI::PTR::ptr,
                                  typename ParamsI::IPTR::iptr>>::Nil>(xs.v())) {
    return std::optional<
        dv<typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr>>();
  } else {
    const auto &[x, xs_] = std::get<typename List<
        std::pair<typename ParamsI::PTR::ptr,
                  typename ParamsI::IPTR::iptr>>::Cons>(xs.v());
    if (std::holds_alternative<Nat::S>(n.v())) {
      const auto &[n_] = std::get<Nat::S>(n.v());
      return collect<ParamsI>(*n_, *xs_);
    } else {
      auto _cs = go_all(std::optional<Nat>(), n, xs);
      if (_cs.has_value()) {
        const List<
            std::pair<typename ParamsI::PTR::ptr,
                      typename ParamsI::IPTR::iptr>> &l = *_cs;
        if (std::holds_alternative<typename List<std::pair<
                typename ParamsI::PTR::ptr,
                typename ParamsI::IPTR::iptr>>::Nil>(l.v())) {
          return eou_ret<
              dv<typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr>>(x);
        } else {
          const auto &[z, _] = std::get<typename List<std::pair<
              typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr>>::Cons>(
              l.v());
          return eou_ret<
              dv<typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr>>(z);
        }
      } else {
        return eou_ret<
            dv<typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr>>(x);
      }
    }
  }
}

struct InlineInnerFixWritesInstance {
  template <Params ParamsI>
  static EOU<dv<typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr>>
  use(const dv<typename ParamsI::PTR::ptr, typename ParamsI::IPTR::iptr> &x) {
    return collect<ParamsI>(
        Nat::o(), List<std::pair<typename ParamsI::PTR::ptr,
                                 typename ParamsI::IPTR::iptr>>::cons(
                      x, List<std::pair<typename ParamsI::PTR::ptr,
                                        typename ParamsI::IPTR::iptr>>::nil()));
  }
};
