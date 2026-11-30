#pragma once
/// @file

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include "small_vector.h"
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
template <typename t> struct Exp;
struct TFunctor_exp;
template <typename t> struct glob;
struct TFunctor_glob;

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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0, a1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a0), nullptr);
        List<T1> &_node =
            (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
        _loop_self = crane_raw(a1);
        continue;
      }
    }
    return std::move(*_root);
  }
};

/// A higher-kinded class whose carrier is a {e composition} -- `fun t => option
/// (Exp t)` -- is recovered correctly at a top-level call, where the
/// emitter writes the synthesised alias:
///
/// Tv::template tfmap\<_crane_carrier_tc\>(...)   // option (Exp t)
///
/// but the same carrier reached through a {e record field}, in the traversal
/// Crane generates for the record, is written as the bare head:
///
/// Tv::template tfmap\<std::optional\>(...)       // WRONG
///
/// `TFunctor<std::optional>` wants `std::optional<std::any>`, while the
/// adapter lambda emitted beside it takes `std::optional<Exp<std::any>>`:
///
/// error: no matching function for call to 'tfmap'
/// note: no known conversion from '(lambda ...)' to
/// 'std::type_identity_t\<TFunctor\<std::optional\>\>' (aka
/// 'std::function\<std::optional\<std::any\>(...,
/// std::optional\<std::any\>)\>')
///
/// The `g_anns : list (Exp t)` field is the control: it takes the same wrong
/// path and is emitted as the bare `tfmap<List>`, but it compiles, because
/// `List` is Crane's own type and its element-wise converting constructor
/// absorbs the mismatch. Ownership of the carrier decides whether the defect
/// is visible, not whether it is present -- so a repair that special-cases
/// std-mapped carriers would silence the error and leave the wrong carrier at
/// every Crane-owned field.
///
/// TFunctor must stay a single-method class: a braces-and-fields class is
/// emitted as a concept with a member carrier alias, which spells every
/// carrier and reproduces nothing. Nothing here is inside a `Module`, because
/// the synthesised alias is emitted at namespace scope while its body names
/// Exp from inside the module -- a second, unrelated defect that would be
/// reported by the same test.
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
                (a0 ? std::make_shared<Exp<t>>(crane_convert<Exp<t>>(*a0))
                    : nullptr),
                (a1 ? std::make_shared<Exp<t>>(crane_convert<Exp<t>>(*a1))
                    : nullptr)};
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const t &>
  Exp<T1> exp_map(F0 &&f) const {
    const Exp<t> *_self = this;

    // Explicit stack replaces the non-tail recursion of exp_map: _call frames
    // are pending calls, _after frames resume a caller.
    struct _call {
      const Exp<t> *_self;
    };

    struct _after_exp_map_in_E_node {
      const Exp<t> *a1;
    };

    struct _after_exp_map_in_E_node_2 {
      Exp<T1> _tmp2;
    };

    using _frame = std::variant<_call, _after_exp_map_in_E_node,
                                _after_exp_map_in_E_node_2>;
    Exp<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const Exp<t> *_self = _f._self;
        auto &&_sv = *_self;
        if (std::holds_alternative<typename Exp<t>::E_leaf>(_sv.v())) {
          const auto &[a0] = std::get<typename Exp<t>::E_leaf>(_sv.v());
          _result = Exp<T1>::e_leaf(f(a0));
        } else {
          const auto &[a0, a1] = std::get<typename Exp<t>::E_node>(_sv.v());
          _stack.emplace_back(_after_exp_map_in_E_node{crane_raw(a1)});
          _stack.emplace_back(_call{crane_raw(a0)});
        }
      } else if (std::holds_alternative<_after_exp_map_in_E_node>(_popped)) {
        auto _f = std::move(std::get<_after_exp_map_in_E_node>(_popped));
        _stack.pop_back();
        const Exp<t> &a1 = *_f.a1;
        _stack.emplace_back(_after_exp_map_in_E_node_2{std::move(_result)});
        _stack.emplace_back(_call{_f.a1});
      } else {
        auto _f = std::move(std::get<_after_exp_map_in_E_node_2>(_popped));
        _stack.pop_back();
        _result = Exp<T1>::e_node(std::move(_f._tmp2), std::move(_result));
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

/// @tparam _tcI0 instance of class TFunctor
template <TFunctor _tcI0, typename T2, typename T3, typename F0>
typename _tcI0::template T<T3> tfmap(F0 &&x,
                                     typename _tcI0::template T<T2> x0) {
  return _tcI0::template tfmap<T2, T3>(x, std::move(x0));
}

struct TFunctor_exp {
  template <typename CraneA0> using T = Exp<CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static Exp<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> a0, Exp<CraneA0> a1) {
    return a1.template exp_map<CraneA1>(std::move(a0));
  }
};

static_assert(TFunctor<TFunctor_exp>);

template <TFunctor _tcI0> struct TFunctor_option {
  template <typename CraneA0>
  using T = std::optional<typename _tcI0::template T<CraneA0>>;

  template <typename CraneA0, typename CraneA1>
  static std::optional<typename _tcI0::template T<CraneA1>>
  tfmap(crane::fn<CraneA1(CraneA0)> f,
        std::optional<typename _tcI0::template T<CraneA0>> o) {
    if (o.has_value()) {
      const typename _tcI0::template T<CraneA0> &x = *o;
      return std::make_optional<typename _tcI0::template T<CraneA1>>(
          _tcI0::template tfmap<CraneA0, CraneA1>(std::move(f), x));
    } else {
      return std::optional<typename _tcI0::template T<CraneA1>>();
    }
  }
};

template <TFunctor _tcI0> struct TFunctor_list {
  template <typename CraneA0>
  using T = List<typename _tcI0::template T<CraneA0>>;

  template <typename CraneA0, typename CraneA1>
  static List<typename _tcI0::template T<CraneA1>>
  tfmap(crane::fn<CraneA1(CraneA0)> f,
        List<typename _tcI0::template T<CraneA0>> l) {
    return l.template map<typename _tcI0::template T<CraneA1>>(
        [=, f = std::move(f)](typename _tcI0::template T<CraneA0> a0) {
          return _tcI0::template tfmap<CraneA0, CraneA1>(f, std::move(a0));
        });
  }
};

template <typename t> struct glob {
  t g_name;
  std::optional<Exp<t>> g_exp;
  List<Exp<t>> g_anns;

  // ACCESSORS
  template <typename CraneU> operator glob<CraneU>() const {
    return {[&]() -> CraneU {
              if constexpr (crane_convertible<CraneU, const t &>) {
                return crane_convert<CraneU>(g_name);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            std::optional<Exp<CraneU>>(g_exp),
            crane_convert<List<Exp<CraneU>>>(g_anns)};
  }
};

struct TFunctor_glob {
  template <typename CraneA0> using T = glob<CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static glob<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f, glob<CraneA0> g) {
    return glob<CraneA1>{
        f(g.g_name), TFunctor_option<TFunctor_exp>::template tfmap<CraneA0,
                                                                   CraneA1>(
                         f, g.g_exp),
        TFunctor_list<TFunctor_exp>::template tfmap<CraneA0, CraneA1>(f,
                                                                      g.g_anns)};
  }
};

static_assert(TFunctor<TFunctor_glob>);

/// The composed carrier at a top-level argument: this one is already correct,
/// and is kept as the control that says the emitter can do it.
template <typename F0>
std::optional<Exp<Nat>> use_option(F0 &&f, const std::optional<Exp<Nat>> &o) {
  return TFunctor_option<TFunctor_exp>::template tfmap<Nat, Nat>(f, o);
}

/// The same carrier through a record field.
template <typename F0> glob<Nat> use_glob(F0 &&f, const glob<Nat> &g) {
  return TFunctor_glob::template tfmap<Nat, Nat>(f, g);
}
