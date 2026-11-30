#pragma once
/// @file
/// A definition of the `~>` (natural-transformation) form whose target is
/// ITree's <tt>Basics\.Monads\.stateT</tt> loses the event-family template
/// parameter
/// from its *head* but keeps referring to it in its *body*, so the emitted
/// `Monad_itree<T1>` dictionary argument is unbound.
///
/// Expected: the head declares every template parameter the body mentions,
/// e.g. `template <Params _tcI0, typename T1, typename T2>`, and the call
/// site's three arguments `<_tcI0, FailE, Nat>` line up with it.
///
/// Actual: the head is `template <Params _tcI0, typename T2>` -- the event
/// slot is erased -- while the body still emits
/// `Monad_stateT<Monad_itree<T1>, env>`, giving
///
/// error: use of undeclared identifier 'T1'
///
/// Note the numbering: the surviving index parameter is still named `T2`, so
/// the erased event kept its `T1` slot in the body's numbering.
///
/// Using ExtLib's record `stateT` instead of ITree's function-shaped
/// <tt>Basics\.Monads\.stateT</tt> does *not* reproduce -- there the head
/// correctly
/// declares `T1`.
///
/// Seen in Vellvm at <tt>vellvm_bench\.h:14705</tt>, from
/// <tt>src/rocq/Semantics/Handlers/Global\.v:62</tt>:
///
/// Definition handle_global_debug {E} \`{FailureE -\< E}
/// : GlobalE ~\> stateT map (itree E) :=
/// fun _ e =\> (res \<- handle_global e;; update_globals_ref e;; ret
/// res)\%monad.
///
/// 11 of the 47 `use of undeclared identifier` errors in that build are this
/// shape.
///
/// Once the head declared `T1`, two further defects in handle were
/// reachable, both on the `vis` with an absurd continuation:
///
/// - The continuation `fun x : void => match x with end` is a lambda whose
/// body only throws, so its deduced return type is `void`, and
/// `itree_vis` cannot read a tree type off it.  The lambda is annotated
/// with its slot's codomain in that case, but the slot it was handed was
/// the tree's {e result} type: `gen_expr_custom_cons` gave the i-th value
/// argument the i-th type argument, which is right for `pair` and wrong
/// for `VisF`, whose second field is `X -> itree E R`.
///
/// - The event reaching `itree_vis` is plain data -- the `subevent`
/// injection into an abstract `E` leaves the bare FailE -- and
/// `itree_vis` took only an event already spelled as a thunk, where
/// `itree_trigger` reified plain data.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include "shared_block.h"
#include <atomic>
#include <concepts>
#include <crane_itree.h>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
struct FailE;
enum class Ev;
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
template <typename I>
concept Params = requires {
  { I::width() } -> std::convertible_to<Nat>;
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

struct Monads {
  template <typename s, template <typename> class m, typename a>
  using stateT = crane::fn<m<std::pair<s, a>>(s)>;

  template <Monad _tcI0, typename T1> struct Monad_stateT {
    template <typename CraneA0>
    using m = crane::fn<typename _tcI0::template m<std::pair<T1, CraneA0>>(T1)>;

    template <typename CraneA0>
    static crane::fn<typename _tcI0::template m<std::pair<T1, CraneA0>>(T1)>
    ret(CraneA0 a) {
      return [=, a = std::move(a)](const T1 &s) {
        return _tcI0::template ret<std::pair<T1, CraneA0>>(std::make_pair(s,
                                                                          a));
      };
    }

    template <typename CraneA0, typename CraneA1>
    static crane::fn<typename _tcI0::template m<std::pair<T1, CraneA1>>(T1)>
    bind(
        crane::fn<typename _tcI0::template m<std::pair<T1, CraneA0>>(T1)> t,
        crane::fn<crane::fn<
            typename _tcI0::template m<std::pair<T1, CraneA1>>(T1)>(CraneA0)> k) {
      return [=, k = std::move(k), t = std::move(t)](const T1 &s) {
        return _tcI0::template bind<std::pair<T1, CraneA0>,
                                    std::pair<T1, CraneA1>>(
            t(s), [=, k = k](const std::pair<T1,
                                             CraneA0> &sa) {
                    return crane::apply2(k, sa.second, sa.first);
                  });
      };
    }
  };
};

struct FailE {
  // DATA
  std::monostate a0;

  // ACCESSORS
  FailE clone() const { return {a0}; }

  // CREATORS
  static FailE Throw_(std::monostate a0) { return {a0}; }
};

enum class Ev { EV0 };
using env = Nat;
template <typename CraneTcArg>
using crane_carrier_tc_609e8855cd7ad294 = std::shared_ptr<ITree<CraneTcArg>>;

/// @tparam _tcI0 instance of class Params
template <Params _tcI0, typename T1>
Monads::template stateT<env, crane_carrier_tc_609e8855cd7ad294, Nat>
step(Nat n) {
  return [=, n = std::move(n)](const Nat &s) {
    return itree_ret(std::make_pair(s, n.add(_tcI0::width())));
  };
}

template <typename T1, typename T2>
Monads::template stateT<env, crane_carrier_tc_609e8855cd7ad294, T2> handle(Ev) {
  return [](const Nat &s)
      -> crane_carrier_tc_609e8855cd7ad294<std::pair<env, T2>> {
    if (s.eqb(Nat::o())) {
      return itree_vis(FailE::Throw_(std::monostate{}), [](crane::obj)
                           -> std::shared_ptr<ITree<std::pair<Nat, T2>>> {
                             throw std::logic_error("absurd case");
                           });
    }
    return itree_ret(std::make_pair(s, crane_convert<T2>(s)));
  };
}

/// @tparam _tcI0 instance of class Params
template <Params _tcI0, typename T1, typename T2>
Monads::template stateT<env, crane_carrier_tc_609e8855cd7ad294, T2>
twice(Ev e) {
  return Monads::template Monad_stateT<Monad_itree<T1>, env>::template bind<T2,
                                                                            T2>(
      handle<T1, T2>(e), [](T2 res) {
        return Monads::template Monad_stateT<Monad_itree<T1>,
                                             env>::template bind<Nat, T2>(
            step<_tcI0, T1>(Nat::s(Nat::o())), [=, res = std::move(res)](Nat) {
              return Monads::template Monad_stateT<Monad_itree<T1>,
                                                   env>::template ret<T2>(res);
            });
      });
}

struct Qf {
  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0>
  static std::shared_ptr<ITree<std::pair<Nat, env>>> use(const Nat &n) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto twice_1 =
        crane::immortal(twice<_tcI0, FailE, Nat>(Ev::EV0));
    return twice_1(n);
  }
};
