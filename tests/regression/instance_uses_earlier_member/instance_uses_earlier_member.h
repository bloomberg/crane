#pragma once
/// @file
/// Crane bug: a section-local instance whose methods use a definition made
/// before it, and definitions after it whose types name its `Type` field.
///
/// The instance is emitted as a struct after the file module's struct,
/// because its methods call the earlier member (`IuMemImpl::empty_st`);
/// the later members are declared inside that struct and spell the field
/// as `typename StateV<_tcI0>::state`, a template not yet declared there:
/// error: no template named 'StateV'
///
/// Reduced from Vellvm, <tt>Semantics/Implementations/Memory\.v</tt>: `Memory1`
/// declares `get_frame_stack : memM Framestack` and friends with
/// `typename MemoryModelStateV<_tcI0>::state`, while `MemoryModelStateV`'s
/// methods call `Memory1::empty_memory_stack`.

#include "crane_fn.h"
#include "fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename A> struct List;
template <typename ptr> struct St;
struct natParams;
using ptr = crane::obj;
using state = crane::obj;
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

  Nat length() const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const List<A> *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = Nat::o();
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[_, a1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename Nat::S(nullptr);
        Nat &_node =
            (_write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename Nat::S>(_node.v_mut()).a0;
        _loop_self = crane_raw(a1);
        continue;
      }
    }
    return std::move(*_root);
  }
};

template <typename state, typename a>
using memM = crane::fn<std::pair<state, a>(state)>;

template <typename ptr> struct St {
  List<ptr> mem;
};

template <Params _tcI0> struct StateV;

struct IuMemImpl {
  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0> static St<typename _tcI0::ptr> empty_st();
  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0>
  static memM<typename StateV<_tcI0>::state, Nat> get_size();
  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0>
  static memM<typename StateV<_tcI0>::state, Nat> get_size2();
};

template <Params _tcI0> struct StateV {
  using ptr = typename _tcI0::ptr;
  using state = St<typename _tcI0::ptr>;

  static St<typename _tcI0::ptr> initial_state() {
    return IuMemImpl::template empty_st<_tcI0>();
  }

  static Nat size_of(St<typename _tcI0::ptr> s) {
    return std::move(s).mem.length();
  }
};

struct natParams {
  using ptr = Nat;

  static Nat zero() { return Nat::o(); }
};

static_assert(Params<natParams>);

struct InstanceUsesEarlierMember {
  static inline const bool is_one =
      crane_any_cast<std::pair<St<typename natParams::ptr>, Nat>>(
          IuMemImpl::template get_size2<natParams>()(
              IuMemImpl::template empty_st<natParams>()))
          .second.eqb(Nat::s(Nat::o()));
};

template <Params _tcI0> St<typename _tcI0::ptr> IuMemImpl::empty_st() {
  return St<typename _tcI0::ptr>{List<typename _tcI0::ptr>::cons(
      _tcI0::zero(), List<typename _tcI0::ptr>::nil())};
}

template <Params _tcI0>
memM<typename StateV<_tcI0>::state, Nat> IuMemImpl::get_size() {
  return [](const typename StateV<_tcI0>::state &s) {
    return std::make_pair(s, StateV<_tcI0>::size_of(s));
  };
}

template <Params _tcI0>
memM<typename StateV<_tcI0>::state, Nat> IuMemImpl::get_size2() {
  return IuMemImpl::template get_size<_tcI0>();
}
