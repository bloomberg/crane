#pragma once
/// @file
/// An eta-expanded handler, inside a definition parameterised by a
/// typeclass, passed to a combinator that applies it as a rank-2
/// natural transformation.  Reduced from Vellvm's
/// Semantics/InterpretationStack.v:60-90 (fused_local and siblings).
///
/// `h : LocalE ~> stateT lenv (itree E)` keeps its quantifier: `h` is a
/// deduced callable, `h T e` the call `h(std::type_identity<T2>{}, e)` (the
/// index of LocalE is erased, so the variable is passed as a tag), and
/// the handler passed for it is a generic lambda forwarding its type
/// parameter, `[]<typename T>(std::type_identity<T>, LocalE x0_) { return
/// handle_local_debug<_tcI0, LocalE, T>(x0_); }`, so `h(e)`'s result is at
/// `T2` with no conversion.

#include "crane_fn.h"
#include "fn.h"
#include "shared_block.h"
#include <atomic>
#include <concepts>
#include <crane_itree.h>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct Nat;
enum class LocalE;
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
};

enum class LocalE { LGET };
using lenv = Nat;
using Big = std::pair<Nat, Nat>;
template <typename CraneTcArg>
using crane_carrier_tc_609e8855cd7ad294 = std::shared_ptr<ITree<CraneTcArg>>;

/// @tparam _tcI0 instance of class Params
template <Params _tcI0, typename T1, typename T2>
Monads::template stateT<lenv, crane_carrier_tc_609e8855cd7ad294, T2>
handle_local_debug(LocalE) {
  return [=](const Nat &s) {
    return itree_ret(
        std::make_pair(s, crane_convert<T2>(s.add(_tcI0::width()))));
  };
}

template <typename T1, typename T2, typename F0>
Monads::template stateT<lenv, crane_carrier_tc_609e8855cd7ad294, T2>
handle_local_stack(F0 &&h, LocalE e) {
  return h(std::type_identity<T2>{}, e);
}

template <typename T1, typename T2>
Monads::template stateT<Big, crane_carrier_tc_609e8855cd7ad294, T2>
on_ls(std::type_identity_t<
    Monads::template stateT<lenv, crane_carrier_tc_609e8855cd7ad294, T2>> c) {
  return [=, c = std::move(c)](const std::pair<Nat, Nat> &b) {
    auto _once1 = c(b.first);
    auto _once2 = [=, b = b](const std::pair<Nat,
                                             T2> &sa) {
      return itree_ret(
          std::make_pair(std::make_pair(sa.first, b.second), sa.second));
    };
    return itree_bind(std::move(_once1), std::move(_once2));
  };
}

/// @tparam _tcI0 instance of class Params
template <Params _tcI0, typename T1>
Monads::template stateT<Big, crane_carrier_tc_609e8855cd7ad294, T1>
fused_local(LocalE e) {
  return on_ls<LocalE, T1>(handle_local_stack<LocalE, T1>(
      []<typename T>(std::type_identity<T>,
                     LocalE x0_) {
        return handle_local_debug<_tcI0, LocalE, T>(x0_);
      },
      e));
}

/// @tparam _tcI0 instance of class Params
template <Params _tcI0>
std::shared_ptr<ITree<std::pair<Big, Nat>>> use(const Nat &n) {
  // Built on the first call and immortal: every thread reads it without
  // touching its counts.
  static const auto fused_local_1 =
      crane::immortal(fused_local<_tcI0, Nat>(LocalE::LGET));
  return fused_local_1(std::make_pair(n, n));
}

struct HandlerLambdaTargUndeclared {
  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0>
  static std::shared_ptr<ITree<std::pair<Big, Nat>>> go(const Nat &x1_) {
    return use<_tcI0>(x1_);
  }
};
