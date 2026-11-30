#pragma once
/// @file
/// Crane bug (runtime): `tfmap` at the plain `list` instance over a list
/// of triples, with a pattern lambda that tfmaps two components (one of
/// them a `list metadata` through `TFunctor_list'`), treats the tuple
/// components as boxed.
///
/// Observed (post-2cfc2c7f3 as installed at the time):
/// tfmap\<List\<std::pair\<std::pair\<Nat, phi\<std::any\>\>,
/// List\<metadata\<std::any\>\>\>\>, ...\>(
/// [](auto \&\&_ec0, List\<std::any\> _ec1) { return TFunctor_list(_ec0, _ec1);
/// }, // list of pairs as list\<any\>
/// `=`(const std::pair\<...\> \&pat) { ... std::any_cast\<...\>(id0) ... //
/// cast of a typed component
/// std::any(tfmap\<phi\<std::any\>, ...\>(...)) ... // boxed inside the pair
/// It compiles; at run time:
/// libc++abi: terminating due to uncaught exception of type
/// std::bad_any_cast: bad any cast
/// With pairs `(id, phi)` and no metadata list the same instance runs
/// correctly.
///
/// Reduced from Vellvm, <tt>Syntax/Traversal\.v:724</tt> `TFunctor_block`
/// (`tfmap (fun '(id,phi,md) => (endo id, tfmap f phi, tfmap f md)) (blk_phis
/// b)`):
/// the Vellvm binary's next runtime throw after let_bound_monad_family and
/// tfunctor_alias_of_applied, in `Traversal::TFunctor_block` via
/// <tt>crane_erase_fn_impl\<std::any, std::pair\<std::pair\<Raw_id,
/// Phi\<std::any\>\>, \.\.\.\>\></tt>.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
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

  bool eqb(const Nat &m) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const Nat *_loop_self = this;
    const Nat *_loop_m = &m;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return false;
        } else {
          const auto &[a00] = std::get<typename Nat::S>(_loop_m->v());
          _loop_self = crane_raw(a0);
          _loop_m = crane_raw(a00);
        }
      }
    }
  }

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
  /// @tparam _tcI0 instance of class TFunctor
  template <TFunctor _tcI0, typename T2, typename T3, typename F0>
  static typename _tcI0::template T<T3>
  tfmap(F0 &&f, typename _tcI0::template T<T2> x) {
    return _tcI0::template tfmap<T2, T3>(f, std::move(x));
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

  template <TFunctor _tcI0> struct TFunctor_list_ {
    template <typename CraneA0>
    using T = List<typename _tcI0::template T<CraneA0>>;

    template <typename CraneA0, typename CraneA1>
    static List<typename _tcI0::template T<CraneA1>>
    tfmap(crane::fn<CraneA1(CraneA0)> f,
          List<typename _tcI0::template T<CraneA0>> a0) {
      return a0.template map<typename _tcI0::template T<CraneA1>>(
          [=, f = std::move(f)](typename _tcI0::template T<CraneA0> a1) {
            return _tcI0::template tfmap<CraneA0, CraneA1>(f, std::move(a1));
          });
    }
  };

  template <typename T> struct phi {
    // DATA
    T t;

    // ACCESSORS
    phi<T> clone() const { return {t}; }

    template <typename CraneU> operator phi<CraneU>() const {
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
    static phi<T> phi0(T t) { return {std::move(t)}; }

    template <typename T1, typename F0> T1 phi_rec(F0 &&f) const {
      return this->template phi_rect<T1>(f);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const T &>
    T1 phi_rect(F0 &&f) const {
      const auto &[t0] = *this;
      return f(t0);
    }
  };

  template <typename T> struct metadata {
    // DATA
    T t;

    // ACCESSORS
    metadata<T> clone() const { return {t}; }

    template <typename CraneU> operator metadata<CraneU>() const {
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
    static metadata<T> md(T t) { return {std::move(t)}; }

    template <typename T1, typename F0> T1 metadata_rec(F0 &&f) const {
      return this->template metadata_rect<T1>(f);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const T &>
    T1 metadata_rect(F0 &&f) const {
      const auto &[t0] = *this;
      return f(t0);
    }
  };

  template <typename T> struct block {
    List<std::pair<std::pair<Nat, phi<T>>, List<metadata<T>>>> blk_phis;

    // ACCESSORS
    template <typename CraneU> operator block<CraneU>() const {
      return {crane_convert<
          List<std::pair<std::pair<Nat, phi<CraneU>>, List<metadata<CraneU>>>>>(
          blk_phis)};
    }
  };

  struct TFunctor_phi {
    template <typename CraneA0> using T = phi<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static phi<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f, phi<CraneA0> p) {
      auto &[t0] = p;
      return phi<CraneA1>::phi0(f(std::move(t0)));
    }
  };

  static_assert(TFunctor<TFunctor_phi>);

  struct TFunctor_md {
    template <typename CraneA0> using T = metadata<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static metadata<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f,
                                   metadata<CraneA0> p) {
      auto &[t0] = p;
      return metadata<CraneA1>::md(f(std::move(t0)));
    }
  };

  static_assert(TFunctor<TFunctor_md>);

  struct TFunctor_block {
    template <typename CraneA0> using T = block<CraneA0>;

    template <typename CraneA0, typename CraneA1>
    static block<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f,
                                block<CraneA0> b) {
      return block<CraneA1>{TFunctor_list::template tfmap<
          std::pair<std::pair<Nat, phi<CraneA0>>, List<metadata<CraneA0>>>,
          std::pair<std::pair<Nat, phi<CraneA1>>, List<metadata<CraneA1>>>>(
          [=, f = std::move(f)](const std::pair<std::pair<Nat, phi<CraneA0>>,
                                                List<metadata<CraneA0>>> &pat) {
            const auto &[y, md] = pat;
            const auto &[id, p] = y;
            return std::make_pair(
                std::make_pair(
                    id, TFunctor_phi::template tfmap<CraneA0, CraneA1>(f, p)),
                TFunctor_list_<TFunctor_md>::template tfmap<CraneA0, CraneA1>(
                    f, md));
          },
          std::move(b).blk_phis)};
    }
  };

  static_assert(TFunctor<TFunctor_block>);
  static inline const block<Nat> b0 = block<Nat>{List<
      std::pair<std::pair<Nat, phi<Nat>>, List<metadata<Nat>>>>::cons(
      std::make_pair(std::make_pair(Nat::s(Nat::o()),
                                    phi<Nat>::phi0(Nat::s(Nat::s(Nat::o())))),
                     List<metadata<Nat>>::cons(metadata<Nat>::md(
                         Nat::s(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))))),
                                               List<metadata<Nat>>::nil())),
      List<std::pair<std::pair<Nat, phi<Nat>>, List<metadata<Nat>>>>::nil())};
  static inline const block<Nat> b1 = TFunctor_block::template tfmap<Nat, Nat>(
      [](const Nat &x) { return Nat::s(x); },
      b0);
  static inline const Nat total = []() {
    auto &&_sv = b1.blk_phis;
    if (std::holds_alternative<typename List<
            std::pair<std::pair<Nat, phi<Nat>>, List<metadata<Nat>>>>::Nil>(
            _sv.v())) {
      return Nat::o();
    } else {
      const auto &[a0, _] = std::get<typename List<
          std::pair<std::pair<Nat, phi<Nat>>, List<metadata<Nat>>>>::Cons>(
          _sv.v());
      const auto &[p0, _] = a0;
      const auto &[id, p1] = p0;
      const auto &[t0] = p1;
      return id.add(t0);
    }
  }();
  static inline const bool is_four =
      total.eqb(Nat::s(Nat::s(Nat::s(Nat::s(Nat::o())))));
};
