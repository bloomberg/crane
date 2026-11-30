#pragma once
/// @file
/// Crane bug: a call whose result is monadic only through a *generic* monad is
/// wrapped in `ret` a second time.
///
/// `map_monad` is generic over `Monad m`, so its ML result type is `m (list B)`
/// with `m` a type variable. Passing it to <tt>ITree\.bind</tt> emits:
///
/// return itree_bind(`&`() -\> std::shared_ptr\<ITree\<List\<tree\>\>\> {
/// return ITree\<List\<tree\>\>::ret(
/// map_monad\<Monad_itree\<std::any\>, tree, tree\>(...));
/// }(), ...)
///
/// error: no viable conversion from
/// 'typename Monad_itree\<std::any\>::template m\<List\<tree\>\>'
/// (aka 'std::shared_ptr\<ITree\<List\<tree\>\>\>') to 'List\<tree\>'
///
/// `map_monad`'s own declaration is right -- it returns `typename
/// _tcI0::template m<List<T3>>` -- so the value handed to `ret` is already a
/// tree, and `ret` wants the thing a tree carries.
///
/// The gate is `is_reified_monadic_expr`, which asks whether the callee's ML
/// result type is monadic.  Every test it makes is against a concrete monad
/// glob, and here the result is an application of the class's own type
/// variable: the monad is known at the call site (the emitted instance
/// argument is `Monad_itree<std::any>`) and unknown in the callee's type.  So
/// the argument is judged not-yet-a-tree and lifted, and the lift is what does
/// not compile.
///
/// Not reachable through a monad that is concrete in the callee's type, which
/// is why the existing reified-itree tests do not show it: `itree_ret_go` and
/// `itree_nested_bind_instance` both name `itree` in the callee.
///
/// Reduced from the Vellvm session's `axiom_itree_eta_lam` and
/// `axiom_section_context_eta`, which are the same single defect reached two
/// ways.  Not itself present in Vellvm.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <crane_itree.h>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename A> struct List;
enum class E1;
template <typename I>
concept Monad = requires {
  typename I::template m<crane::obj>;
  {
    I::template ret<crane::obj>(std::declval<crane::obj>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
  {
    I::template bind<crane::obj, crane::obj>(
        std::declval<typename I::template m<crane::obj>>(),
        std::declval<crane::fn<typename I::template m<crane::obj>(crane::obj)>>())
  } -> std::convertible_to<typename I::template m<crane::obj>>;
};

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O.
/// Numbers in nat can be denoted using a decimal notation;
/// e.g. `3%nat` abbreviates `S (S (S O))`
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

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        auto _cell = typename Nat::S(nullptr);
        Nat &_node =
            (_write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename Nat::S>(_node.v_mut()).a0;
        _loop_self = crane_raw(a0);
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
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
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

enum class E1 { E1 };

struct GenericMonadResultRewrapped {
  /// Generic over `Monad m`: the result type is an application of a type
  /// variable, which is what the reification gate cannot read.
  ///
  /// @tparam _tcI0 instance of class Monad
  template <Monad _tcI0, typename T2, typename T3>
  static typename _tcI0::template m<List<T3>>
  map_monad(const std::type_identity_t<
      crane::fn<typename _tcI0::template m<T3>(T2)>> &f,
            const List<T2> &l) {
    if (std::holds_alternative<typename List<T2>::Nil>(l.v())) {
      return _tcI0::template ret<List<T3>>(List<T3>::nil());
    } else {
      const auto &[a0, a1] = std::get<typename List<T2>::Cons>(l.v());
      const List<T2> &a1_value = *a1;
      return _tcI0::template bind<T3, List<T3>>(
          f(a0), [=, a1_value = a1_value, f = f](const T3 &y) {
            return _tcI0::template bind<List<T3>, List<T3>>(
                map_monad<_tcI0, T2, T3>(f, a1_value),
                [=, y = y](const List<T3> &ys) {
                  return _tcI0::template ret<List<T3>>(List<T3>::cons(y, ys));
                });
          });
    }
  }

  static std::shared_ptr<ITree<Nat>> twice(Nat n);
  /// The first argument of <tt>ITree\.bind</tt> is a generic-monad call result,
  /// so it
  /// is already a tree and must not be lifted again.
  static std::shared_ptr<ITree<List<Nat>>> run(const List<Nat> &l);
  static std::shared_ptr<ITree<List<Nat>>> go(const List<Nat> &x0_);
};
