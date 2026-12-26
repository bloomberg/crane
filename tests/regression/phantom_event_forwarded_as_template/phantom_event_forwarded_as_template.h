#pragma once
/// @file
/// Two aliases over one section variable disagree about its {e kind}.
///
/// `semantic_function` applies `E` -- `itree E _` -- which the reified backend
/// erases, so `E` is spelled nowhere in the rendered type and comes out
/// phantom, `typename e = void`. `intrinsic_definitions` never applies `E`; it
/// only forwards it into `semantic_function`. With no application of its own,
/// its kind is read from `E`'s Rocq type `Type -> Type` and emitted faithfully
/// as `template <typename> class e` -- which is then passed to the `typename`
/// slot the first alias declared:
///
/// error: use of template template parameter 'e' requires template arguments.
///
/// Erasure is what makes them disagree: it removes the evidence of arity from
/// the applier and leaves it in the forwarder. Neither alias is wrong read
/// alone.
///
/// `phantom_alias_targ_unbound` is the same pair of definitions and does {e
/// not} reproduce this -- there both aliases come out phantom. The difference
/// is the promoted class field: with a `ptr` in the parameter list the
/// forwarder's rendered type spells something, and the phantom judgement that
/// covered the whole list no longer covers `e` with it.
///
/// Seen in Vellvm at `vellvm_bench.h:15261`, from
/// `rocq/Semantics/IntrinsicsDefinitions.v:380`, with four more locations
/// downstream of it: `defined_intrinsics`'s declaration and definition
/// (`:17285`, `:55521`) and its one call site (`:63054`, `:63055`).

#include <atomic>
#include <concepts>
#include <crane_itree.h>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

using ptr = crane::obj;
struct Nat;
template <typename I>
concept Params = requires {
  typename I::ptr;
  { I::width() } -> std::convertible_to<Nat>;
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

enum class FailE { THROW };
template <typename ptr, typename E = void>
using semantic_function =
    crane::fn<std::shared_ptr<ITree<Nat>>(List<ptr>, std::optional<ptr>)>;
template <typename ptr, typename E>
using intrinsic_definitions = List<std::pair<Nat, semantic_function<ptr, E>>>;

template <Params ParamsI, typename E>
semantic_function<typename ParamsI::ptr, E> one() {
  return [=](List<typename ParamsI::ptr>,
             std::optional<typename ParamsI::ptr>) {
    return itree_ret(ParamsI::width());
  };
}

template <Params ParamsI, typename E>
intrinsic_definitions<typename ParamsI::ptr, E> defined_intrinsics() {
  return List<std::pair<Nat, crane::fn<std::shared_ptr<ITree<Nat>>(
                                 List<typename ParamsI::ptr>,
                                 std::optional<typename ParamsI::ptr>)>>>::cons(
      std::make_pair(Nat::o(), one<ParamsI, E>()),
      List<std::pair<Nat, crane::fn<std::shared_ptr<ITree<Nat>>(
                              List<typename ParamsI::ptr>,
                              std::optional<typename ParamsI::ptr>)>>>::nil());
}

struct PhantomEventForwardedAsTemplate {
  template <Params ParamsI>
  static intrinsic_definitions<typename ParamsI::ptr, FailE> use() {
    return defined_intrinsics<ParamsI, FailE>();
  }
};
