#pragma once
/// @file
/// A generic lambda reaches `crane_erase_fn`'s callability probe, and the
/// probe instantiates it at `std::any`, where its structured binding tries to
/// decompose `std::any` itself.
///
/// Vellvm's `TFunctor_modul` (rocq/Syntax/Traversal.v:859) maps over its type
/// definitions with a pattern lambda:
///
/// tfmap (fun '(id,t) =\> (id, f t)) (m_type_defs m)
///
/// Crane emits the pattern as a structured binding inside a *generic* lambda,
/// and `Traversal::tfmap` passes it to `crane_erase_fn`:
///
/// `=`(const auto\& pat) mutable {
/// const auto\& `id, t` = pat;
/// return std::make_pair(std::any(std::any_cast\<Ident\>(id)),
/// std::any(crane_call_erased(f, t)));
/// }
///
/// In `crane_erase_fn` (theories/cpp/crane_fn.h:94) the first branch,
/// `requires { std::function{f}; }`, cannot fire -- CTAD does not apply to a
/// generic lambda -- so control reaches the second:
///
/// } else if constexpr (!requires { f(std::declval\<std::any\>()); }) {
///
/// which substitutes `std::any` for `pat`.  The structured binding is in the
/// lambda's *body*, not its signature, so this is not a substitution failure
/// that the probe can absorb.  It is a hard error, twice, one per private
/// member:
///
/// error: cannot bind private member '__h_' of 'std::any'
/// error: cannot bind private member '__s_' of 'std::any'
///
/// The instantiation chain in Vellvm, shortest first:
///
/// Traversal::tfmap\<List::list, std::pair\<Ident, std::any\>, LAMBDA,
/// std::pair\<std::any, std::any\>\>       vellvm_bench.h:13003
/// -\> crane_erase_fn\<std::any, LAMBDA\&\>                vellvm_bench.h:12791
/// -\> requires { f(std::declval\<std::any\>()) }       crane_fn.h:95
///
/// This surfaced at 486862356 only because the carrier fix let instantiation
/// reach it; the lambda itself is unchanged.
///
/// NOTE ON MEASURING IT: compile the .cpp, not the .h.  run is only declared
/// in the header, so nothing instantiates the template and the header alone
/// reports zero errors.
///
/// Expected: the probe is well-formed and selects a branch, rather than being
/// a hard error.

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
struct TFunctor_list;
struct ident;
template <typename T> struct box;
struct TFunctor_box;
template <typename T, typename Body> struct pairs;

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

  bool ltb(const Nat &m) const {
    return Nat::s(crane::shared_child(this)).leb(m);
  }

  bool leb(const Nat &m) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const Nat *_loop_self = this;
    const Nat *_loop_m = &m;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        return true;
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

/// @tparam _tcI0 instance of class TFunctor
template <TFunctor _tcI0, typename T2, typename T3, typename F0>
typename _tcI0::template T<T3> tfmap(F0 &&f, typename _tcI0::template T<T2> x) {
  return _tcI0::template tfmap<T2, T3>(f, std::move(x));
}

struct TFunctor_list {
  template <typename CraneA0> using T = List<CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static List<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> a0, List<CraneA0> a1) {
    return a1.template map<CraneA1>(std::move(a0));
  }
};

static_assert(TFunctor<TFunctor_list>);

struct ident {
  Nat i_name;
};

template <typename T> struct box {
  T b_payload;

  // ACCESSORS
  template <typename CraneU> operator box<CraneU>() const {
    return {[&]() -> CraneU {
      if constexpr (crane_convertible<CraneU, const T &>) {
        return crane_convert<CraneU>(b_payload);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }
};

struct TFunctor_box {
  template <typename CraneA0> using T = box<CraneA0>;

  template <typename CraneA0, typename CraneA1>
  static box<CraneA1> tfmap(crane::fn<CraneA1(CraneA0)> f, box<CraneA0> b) {
    return box<CraneA1>{f(std::move(b).b_payload)};
  }
};

static_assert(TFunctor<TFunctor_box>);

template <typename T, typename Body> struct pairs {
  List<std::pair<ident, T>> p_defs;
  Body p_body;

  // ACCESSORS
  template <typename CraneU0, typename CraneU1>
  operator pairs<CraneU0, CraneU1>() const {
    return {crane_convert<List<std::pair<ident, CraneU0>>>(p_defs),
            [&]() -> CraneU1 {
              if constexpr (crane_convertible<CraneU1, const Body &>) {
                return crane_convert<CraneU1>(p_body);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }
};

template <TFunctor _tcI0> struct TFunctor_pairs {
  template <typename CraneA0>
  using T = pairs<CraneA0, typename _tcI0::template T<CraneA0>>;

  template <typename CraneA0, typename CraneA1>
  static pairs<CraneA1, typename _tcI0::template T<CraneA1>>
  tfmap(crane::fn<CraneA1(CraneA0)> f,
        pairs<CraneA0, typename _tcI0::template T<CraneA0>> m) {
    return pairs<CraneA1, typename _tcI0::template T<CraneA1>>{
        TFunctor_list::template tfmap<std::pair<ident, CraneA0>,
                                      std::pair<ident, CraneA1>>(
            [=](std::pair<ident, CraneA0> pat) {
              auto [id, t] = std::move(pat);
              return std::make_pair(std::move(id), f(std::move(t)));
            },
            m.p_defs),
        _tcI0::template tfmap<CraneA0, CraneA1>(f, m.p_body)};
  }
};

pairs<bool, box<bool>> run(const pairs<Nat, box<Nat>> &m);
