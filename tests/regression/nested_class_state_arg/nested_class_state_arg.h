#pragma once
/// @file
/// Crane bug: a type field reached through a class *substructure*
/// (`mm_state :: MemState`, `state` a field of `MemState`) under
/// `Existing Instance` is left unresolved, and the call site boxes the whole
/// argument pair.
///
/// Observed (86aac86af): static Nat interp_it(const std::pair\<state,
/// std::pair\<List\<Nat\>, Nat\>\> \&s) // `state`: file-scope std::any ...
/// return interp_it\<_tcI0\>(std::make_pair(
/// std::any(MemStateV\<_tcI0\>::initial_state()),
/// std::any(std::make_pair(List\<Nat\>::cons(...), ...)))); The second
/// component is boxed although the parameter's second component is the concrete
/// `std::pair<List<Nat>, Nat>`. Diagnostic: error: no matching function for
/// call to 'interp_it' With the type field on a flat class
/// (<tt>Class MM := { mstate : Type ; \.\.\. }</tt>, no substructure, no
/// Existing Instance) the same shape compiles.
///
/// Reduced from Vellvm: `Interfaces/Memory.v` (`MemoryModelState.state`,
/// `MemoryModelPrimitives.mm_state :: MemoryModelState`),
/// `Semantics/InterpretationStack.v`
/// (`Existing Instance MemoryModelPrimitivesV`, `FusedS := state * ...`,
/// `interp_mcfg {R} (t : MCFGtop R) s := ...`) and `TopLevel.v:304`
/// (`interp_mcfg t (initial_state, ((Build_stack_frame ...,[]), Maps.empty))`):
/// Vellvm's remaining `no matching function for call to 'interp_mcfg'`, whose
/// argument is
/// std::make_pair(std::any(MemoryModelPrimitivesV\<_tcI0\>::mm_state::initial_state()),
/// std::any(std::make_pair(...stack...)))

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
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
    // Tail recursion as a loop.
    const Nat *cur = this;
    const Nat *cur_m = &m;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[n_] = std::get<Nat::S>(_sv.v());
        if (std::holds_alternative<Nat::O>(cur_m->v())) {
          return false;
        } else {
          const auto &[m_] = std::get<Nat::S>(cur_m->v());
          cur = n_.get();
          cur_m = m_.get();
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

template <typename I>
concept Params = requires {
  typename I::ptr;
} && (requires {
  {
    I::zero()
  }
  -> std::convertible_to<typename I::ptr>;
} || requires {
  {
    I::zero
  }
  -> std::convertible_to<typename I::ptr>;
});
template <typename I>
concept MemState = requires {
  typename I::state;
} && (requires {
  {
    I::initial_state()
  }
  -> std::convertible_to<typename I::state>;
} || requires {
  {
    I::initial_state
  }
  -> std::convertible_to<typename I::state>;
});
template <typename I>
concept MemPrims = requires {
  typename I::mm_state;
  { I::bump(std::declval<Nat>()) } -> std::convertible_to<Nat>;
};

struct NestedClassStateArg {
  using ptr = crane::obj;
  using state = crane::obj;

  template <typename ptr> struct St {
    List<ptr> mem;
  };

  template <Params ParamsI> struct MemStateV {
    using ptr = typename ParamsI::ptr;
    using state = St<typename ParamsI::ptr>;

    static St<typename ParamsI::ptr> initial_state() {
      return St<typename ParamsI::ptr>{List<typename ParamsI::ptr>::nil()};
    }
  };

  template <Params ParamsI> struct MemPrimsV {
    using mm_state = MemStateV<ParamsI>;
    using ptr = typename ParamsI::ptr;
    using state = typename mm_state::state;

    static Nat bump(Nat x) { return Nat::s(std::move(x)); }
  };

  template <typename S, typename F0>
    requires std::is_invocable_r_v<Nat, F0 &, const S &>
  static Nat run_st(F0 &&f, const S &x) {
    return f(x);
  }

  template <typename ptr>
  using FusedS = std::pair<St<ptr>, std::pair<List<Nat>, Nat>>;

  template <Params ParamsI>
  static Nat interp_it(const FusedS<typename ParamsI::ptr> &s) {
    return run_st<FusedS<typename ParamsI::ptr>>(
        [](const std::pair<St<typename ParamsI::ptr>,
                           std::pair<List<Nat>, Nat>> &st) {
          return st.second.second;
        },
        s);
  }

  template <Params ParamsI> static Nat start() {
    return interp_it<ParamsI>(std::make_pair(
        MemStateV<ParamsI>::initial_state(),
        std::make_pair(
            List<Nat>::cons(
                Nat::s(Nat::o()),
                List<Nat>::cons(Nat::s(Nat::s(Nat::o())), List<Nat>::nil())),
            Nat::s(Nat::s(Nat::s(Nat::o()))))));
  }

  struct natParams {
    using ptr = Nat;

    static Nat zero() { return Nat::o(); }
  };

  static_assert(Params<natParams>);
  static inline const bool is_three =
      start<natParams>().eqb(Nat::s(Nat::s(Nat::s(Nat::o()))));
};
