#pragma once
/// @file
/// Crane bug (runtime): `tfmap` at the plain `list` instance over a list of
/// triples, with a pattern lambda that tfmaps two components (one of them a
/// `list metadata` through `TFunctor_list'`), treats the tuple components as
/// boxed.
///
/// Observed (post-2cfc2c7f3 as installed at the time):
/// tfmap\<List\<std::pair\<std::pair\<Nat, phi\<std::any\>\>,
/// List\<metadata\<std::any\>\>\>\>, ...\>( [](auto \&\&_ec0, List\<std::any\>
/// _ec1) { return TFunctor_list(_ec0, _ec1); }, // list of pairs as list\<any\>
/// `=`(const std::pair\<...\> \&pat) { ... std::any_cast\<...\>(id0) ... //
/// cast of a typed component std::any(tfmap\<phi\<std::any\>, ...\>(...)) ...
/// // boxed inside the pair It compiles; at run time: libc++abi: terminating
/// due to uncaught exception of type std::bad_any_cast: bad any cast With pairs
/// `(id, phi)` and no metadata list the same instance runs correctly.
///
/// Reduced from Vellvm, `Syntax/Traversal.v:724` `TFunctor_block`
/// (`tfmap (fun '(id,phi,md) => (endo id, tfmap f phi, tfmap f md)) (blk_phis b)`):
/// the Vellvm binary's next runtime throw after let_bound_monad_family and
/// tfunctor_alias_of_applied, in `Traversal::TFunctor_block` via
/// `crane_erase_fn_impl<std::any, std::pair<std::pair<Raw_id, Phi<std::any>>, ...>>`.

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

struct TfunctorListOfTriples {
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

  template <typename T> struct phi {
    // DATA
    T t;

    // ACCESSORS
    phi<T> clone() const { return {t}; }

    template <typename U>
      requires crane_convertible<U, const T &>
    operator phi<U>() const {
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
    static phi<T> phi0(T t) { return {std::move(t)}; }

    template <typename T1, typename F> T1 phi_rec(F &&phi0) const {
      return this->template phi_rect<T1>(phi0);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const T &>
    T1 phi_rect(F &&phi0) const {
      const auto &[t] = *this;
      return phi0(t);
    }
  };

  template <typename T> struct metadata {
    // DATA
    T t;

    // ACCESSORS
    metadata<T> clone() const { return {t}; }

    template <typename U>
      requires crane_convertible<U, const T &>
    operator metadata<U>() const {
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
    static metadata<T> md(T t) { return {std::move(t)}; }

    template <typename T1, typename F> T1 metadata_rec(F &&md) const {
      return this->template metadata_rect<T1>(md);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const T &>
    T1 metadata_rect(F &&md) const {
      const auto &[t] = *this;
      return md(t);
    }
  };

  template <typename T> struct block {
    List<std::pair<std::pair<Nat, phi<T>>, List<metadata<T>>>> blk_phis;

    // ACCESSORS
    template <typename U>
      requires crane_convertible<U, const T &>
    operator block<U>() const {
      return {crane_convert<
          List<std::pair<std::pair<Nat, phi<U>>, List<metadata<U>>>>>(blk_phis)};
    }
  };

  struct TFunctor_phi {
    template <typename A0> using T = phi<A0>;

    template <typename A0, typename A1>
    static phi<A1> tfmap(crane::fn<A1(A0)> f, phi<A0> p) {
      auto &[t] = p;
      return phi<A1>::phi0(f(std::move(t)));
    }
  };

  static_assert(TFunctor<TFunctor_phi>);

  struct TFunctor_md {
    template <typename A0> using T = metadata<A0>;

    template <typename A0, typename A1>
    static metadata<A1> tfmap(crane::fn<A1(A0)> f, metadata<A0> p) {
      auto &[t] = p;
      return metadata<A1>::md(f(std::move(t)));
    }
  };

  static_assert(TFunctor<TFunctor_md>);

  struct TFunctor_block {
    template <typename A0> using T = block<A0>;

    template <typename A0, typename A1>
    static block<A1> tfmap(crane::fn<A1(A0)> f, block<A0> b) {
      return block<A1>{TFunctor_list::template tfmap<
          std::pair<std::pair<Nat, phi<A0>>, List<metadata<A0>>>,
          std::pair<std::pair<Nat, phi<A1>>, List<metadata<A1>>>>(
          [=, f = std::move(f)](
              const std::pair<std::pair<Nat, phi<A0>>,
                              List<metadata<A0>>> &pat) {
            const auto &[y, md] = pat;
            const auto &[id, p] = y;
            return std::make_pair(
                std::make_pair(id, TFunctor_phi::template tfmap<A0, A1>(f, p)),
                TFunctor_list_<TFunctor_md>::template tfmap<A0, A1>(f, md));
          },
          std::move(b).blk_phis)};
    }
  };

  static_assert(TFunctor<TFunctor_block>);
  static inline const block<Nat> b0 = block<Nat>{List<
      std::pair<std::pair<Nat, phi<Nat>>, List<metadata<Nat>>>>::cons(
      std::make_pair(std::make_pair(Nat::s(Nat::o()),
                                    phi<Nat>::phi0(Nat::s(Nat::s(Nat::o())))),
                     List<metadata<Nat>>::cons(
                         metadata<Nat>::md(
                             Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))),
                         List<metadata<Nat>>::nil())),
      List<std::pair<std::pair<Nat, phi<Nat>>, List<metadata<Nat>>>>::nil())};
  static inline const block<Nat> b1 = TFunctor_block::template tfmap<Nat, Nat>(
      [](const Nat &x) { return Nat::s(x); },
      b0);
  static inline const Nat total = []() {
    auto &&_sv = b1.blk_phis;
    if (std::holds_alternative<
            List<std::pair<std::pair<Nat, phi<Nat>>,
                           List<metadata<Nat>>>>::Nil>(_sv.v())) {
      return Nat::o();
    } else {
      const auto &[p, _] = std::get<
          List<std::pair<std::pair<Nat, phi<Nat>>, List<metadata<Nat>>>>::Cons>(
          _sv.v());
      const auto &[p0, _] = p;
      const auto &[id, p1] = p0;
      const auto &[t] = p1;
      return id.add(t);
    }
  }();
  static inline const bool is_four =
      total.eqb(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))));
};
