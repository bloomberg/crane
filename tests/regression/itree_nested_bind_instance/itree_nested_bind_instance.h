#pragma once
/// @file
/// Crane bug: a `bind` nested inside another `bind`'s continuation is emitted
/// with an empty first template argument -- the Monad instance is resolved to
/// nothing.
///
/// g is `itree_poly_event_arg`'s program with a second `bind`.  The outer
/// one is mapped correctly to `itree_bind`; the inner one falls back to the
/// generic `Monad0::bind`, whose first template parameter is the instance,
/// and that instance prints as nothing:
///
/// template \<Monad _tcI0, typename T2, typename T3, typename F1\>
/// static typename _tcI0::template m\<T3\> bind(...);
/// ...
/// return itree_bind(x, `=`(const Nat \&a) mutable {
/// return Monad0::template bind\<, Nat, Nat\>(x, `=`(const Nat \&b) mutable {
/// ^^ the instance is missing
/// return Monad0::template ret\<, Nat\>(a.add(b));
/// });
/// });
///
/// A `Monad` instance that is a class *parameter* comes out right --
/// `Monad0::template bind<_tcI0, Nat, Nat>` -- so this is specific to the
/// instance supplied by <tt>Monads\.ITreeReified</tt>.
///
/// Expected: the outer and the inner `bind` to be spelled the same way.
/// Actual:   error: expected expression
///
/// Seen in Vellvm 273 times: 160 `bind<,`, 87 `ret<,`, 16 `map_monad<,`, and
/// a tail of `fmap<,`, `loop_monad<,`, `interp<,`, `interp_state<,`.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <crane_itree.h>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Nat;

struct ItreeNestedBindInstance {
  static std::shared_ptr<ITree<Nat>> use(const Nat &n);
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

std::shared_ptr<ITree<Nat>> g(std::shared_ptr<ITree<Nat>> x);
