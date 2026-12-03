#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

/// A class with an abstract carrier `M`, as Vellvm's `Map` has an abstract
/// `map`. `add` takes the carrier as its last argument; that is the parameter
/// whose type goes missing.
template <typename I, typename K, typename V, typename M>
concept Map = requires {
  { I::empty() } -> std::convertible_to<M>;
  {
    I::add(std::declval<K>(), std::declval<V>(), std::declval<M>())
  } -> std::convertible_to<M>;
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
    requires std::is_invocable_r_v<T1, F &, A &, T1 &&>
  T1 fold_right(F &&f, T1 a0) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right {
      A b;
    };

    using _frame = std::variant<_call, _after_fold_right>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = std::move(std::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, std::move(_result));
      }
    }
    return _result;
  }
};

/// A concrete carrier. The instance's `add` takes `list (nat * nat)`, not the
/// class's abstract `M`.
struct map_alist {
  static List<std::pair<Nat, Nat>> empty() {
    return List<std::pair<Nat, Nat>>::nil();
  }

  static List<std::pair<Nat, Nat>> add(Nat k, Nat v,
                                       List<std::pair<Nat, Nat>> m) {
    return List<std::pair<Nat, Nat>>::cons(
        std::make_pair(std::move(k), std::move(v)), std::move(m));
  }
};

static_assert(Map<map_alist, Nat, Nat, List<std::pair<Nat, Nat>>>);
/// A class method applied to fewer arguments than it declares, where the class
/// parameter the missing one is typed at is the abstract carrier.
///
/// `fun '(x, d) => add x d` gives `add` two of its three arguments. The call
/// resolves to the instance, whose `add` takes `List<std::pair<Nat, Nat>>`; the
/// missing parameter used to be typed from the {i class}, whose `M` is abstract
/// and erases to `std::any`:
///
/// return `=`(std::any _sat0) mutable { return map_alist::add(x, d, _sat0); };
/// error: no viable conversion from 'std::any' to 'List\<std::pair\<Nat,
/// Nat\>\>'.
///
/// Nothing distinguished the two sources while the call was saturated, because
/// then both sides erase and agree by accident.
///
/// The second half is where the missing parameter is written. `fold_right`
/// takes `(pair, list) -> list`, and a parameter synthesised after the lambda
/// has been built lands {i inside} it, giving `pair -> (list -> list)`:
///
/// error: no matching member function for call to 'fold_right'.
///
/// Seen in Vellvm at `vellvm_bench.h:15411`, from
/// `Semantics/Handlers/Stack.v:55`:
///
/// let init := List.fold_right (fun '(x,dv) =\> Maps.add x dv) Maps.empty args.
List<std::pair<Nat, Nat>> build(const List<std::pair<Nat, Nat>> &l);
/// The control: the same `add`, saturated. Its third argument has a type at the
/// call site, so nothing has to be synthesised, and this compiled all along.
List<std::pair<Nat, Nat>> build_saturated(const List<std::pair<Nat, Nat>> &l);

template <typename F>
  requires std::is_invocable_r_v<List<std::pair<Nat, Nat>>, F &,
                                 const List<std::pair<Nat, Nat>> &>
List<std::pair<Nat, Nat>> apply_it(F &&f, const List<std::pair<Nat, Nat>> &x) {
  return f(x);
}

/// The partial application in an argument position, with no lambda anywhere.
/// `build` is no longer a witness for the parameter's {i type}: writing the
/// missing binder into the term is what fixed the currying, and a term that
/// writes its binders has nothing left to synthesise. Here there is no lambda
/// to write a binder into, so the parameter is still synthesised at the C++
/// level, and still has to be typed from the instance rather than from the
/// class.
List<std::pair<Nat, Nat>> partial(const Nat &k, const Nat &v,
                                  const List<std::pair<Nat, Nat>> &l);
