#pragma once
/// @file
/// Crane bug (regression in f296b8556 / 287b34bb5): definitions that use a
/// section-local instance's type field (`state` of `MemStateV`) spell it
/// two different ways: `typename MemStateV<_tcI0>::state` in one
/// definition, bare `state` (the file-scope `std::any` fallback) in the
/// next.
///
/// Observed (287b34bb5):
/// template \<Params _tcI0\>
/// static memM\<typename MemStateV\<_tcI0\>::state, Nat\> get_size() { ... }
/// template \<Params _tcI0\>
/// static memM\<state, Nat\> get_size2() { return ... get_size\<_tcI0\>() ... }
/// Diagnostic:
/// error: no viable conversion from returned value of type
/// 'memM\<typename MemStateV\<natParams\>::state, <tt>\.\.\.</tt>\>' to
/// function
/// return type 'memM\<state, <tt>\.\.\.</tt>\>'
///
/// In Vellvm the same split shows up in `Memory1` (Implementations/Memory.v,
/// `Instance MemoryModelStateV` at :353 and `get_frame_stack : memM Framestack`
/// at :413 onwards), with more consequences: the declarations
/// in the struct say `MemoryModelStateV<_tcI0>::state` while the struct
/// `MemoryModelStateV` is only declared later (`no template named
/// 'MemoryModelStateV'` x6, `expected member name or ';'` x5), the
/// out-of-line definitions say `state` (`out-of-line definition of
/// 'get_frame_stack' does not match any declaration in 'Memory1'` etc.),
/// and one body writes `MemoryModelStateV<std::any>` (<tt>constraints not
/// satisfied \.\.\. with _tcI0 = std::any</tt>). 27 of Vellvm's 33 errors on
/// 287b34bb5.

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

struct SectionInstanceStateField {
  using ptr = crane::obj;
  using state = crane::obj;
  template <typename state, typename a>
  using memM = crane::fn<std::pair<state, a>(state)>;

  template <typename ptr> struct St {
    List<ptr> mem;
  };

  template <Params _tcI0> struct MemStateV {
    using ptr = typename _tcI0::ptr;
    using state = St<typename _tcI0::ptr>;

    static St<typename _tcI0::ptr> initial_state() {
      return St<typename _tcI0::ptr>{List<typename _tcI0::ptr>::nil()};
    }

    static Nat size_of(St<typename _tcI0::ptr> s) {
      return std::move(s).mem.length();
    }
  };

  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0>
  static memM<typename MemStateV<_tcI0>::state, Nat> get_size() {
    return [](const typename MemStateV<_tcI0>::state &s) {
      return std::make_pair(s, MemStateV<_tcI0>::size_of(s));
    };
  }

  /// @tparam _tcI0 instance of class Params
  template <Params _tcI0>
  static memM<typename MemStateV<_tcI0>::state, Nat> get_size2() {
    return get_size<_tcI0>();
  }

  struct natParams {
    using ptr = Nat;

    static Nat zero() { return Nat::o(); }
  };

  static_assert(Params<natParams>);
  static inline const bool is_zero =
      crane_any_cast<std::pair<St<typename natParams::ptr>, Nat>>(get_size2<
          natParams>()(
          St<typename natParams::ptr>{List<typename natParams::ptr>::nil()}))
          .second.eqb(Nat::o());
};
