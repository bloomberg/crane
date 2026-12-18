#pragma once
/// @file
/// Crane bug: a section-local instance whose methods use a definition made
/// before it, and definitions after it whose types name its `Type` field.
///
/// The instance is emitted as a struct after the file module's struct, because
/// its methods call the earlier member (`IuMemImpl::empty_st`); the later
/// members are declared inside that struct and spell the field as
/// `typename StateV<_tcI0>::state`, a template not yet declared there: error:
/// no template named 'StateV'.
///
/// Reduced from Vellvm, `Semantics/Implementations/Memory.v`: `Memory1`
/// declares `get_frame_stack : memM Framestack` and friends with
/// `typename MemoryModelStateV<_tcI0>::state`, while `MemoryModelStateV`'s
/// methods call `Memory1::empty_memory_stack`.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

using ptr = crane::obj;
using state = crane::obj;
struct Nat;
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
  { I::size_of(std::declval<typename I::state>()) } -> std::convertible_to<Nat>;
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

  Nat length() const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      auto _cell = typename Nat::S(nullptr);
      Nat &_node = _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                          : _root.emplace(std::move(_cell));
      _write = &std::get<typename Nat::S>(_node.v_mut()).a0;
      cur = l_.get();
    }
    auto _value = Nat::o();
    (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

template <typename state, typename A>
using memM = crane::fn<std::pair<state, A>(state)>;

template <typename ptr> struct St {
  List<ptr> mem;
};

template <Params ParamsI> struct StateV {
  using ptr = typename ParamsI::ptr;
  using state = St<typename ParamsI::ptr>;
  static St<typename ParamsI::ptr> initial_state();

  static Nat size_of(St<typename ParamsI::ptr> s) {
    return std::move(s).mem.length();
  }
};

struct IuMemImpl {
  template <Params ParamsI> static St<typename ParamsI::ptr> empty_st();
  template <Params ParamsI>
  static memM<typename StateV<ParamsI>::state, Nat> get_size();
  template <Params ParamsI>
  static memM<typename StateV<ParamsI>::state, Nat> get_size2();
};

template <Params ParamsI>
St<typename ParamsI::ptr> StateV<ParamsI>::initial_state() {
  return IuMemImpl::template empty_st<ParamsI>();
}

struct natParams {
  using ptr = Nat;

  static Nat zero() { return Nat::o(); }
};

static_assert(Params<natParams>);

struct InstanceUsesEarlierMember {
  static inline const bool is_one =
      crane_any_cast<std::pair<St<natParams::ptr>, Nat>>(
          IuMemImpl::get_size2<natParams>()(IuMemImpl::empty_st<natParams>()))
          .second.eqb(Nat::s(Nat::o()));
};

template <Params ParamsI> St<typename ParamsI::ptr> IuMemImpl::empty_st() {
  return St<typename ParamsI::ptr>{List<typename ParamsI::ptr>::cons(
      ParamsI::zero(), List<typename ParamsI::ptr>::nil())};
}

template <Params ParamsI>
memM<typename StateV<ParamsI>::state, Nat> IuMemImpl::get_size() {
  return [](const typename StateV<ParamsI>::state &s) {
    return std::make_pair(s, StateV<ParamsI>::size_of(s));
  };
}

template <Params ParamsI>
memM<typename StateV<ParamsI>::state, Nat> IuMemImpl::get_size2() {
  return get_size<ParamsI>();
}
