#pragma once
/// @file

#include "crane_fn.h"
#include "lazy.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <utility>
#include <variant>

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

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: generated program, shrunk by ephyra and delta-reduced
/// (unrelated-looking declarations kept are needed for the trigger).
///
/// In a module instantiating a module type with `t := bool`, `op` applies the
/// class method `mop` to two lets (one binding an unused `inr`): under
/// CRANE_CHECK_IR=1 "coercion position: a coercion in M3_2.op is lowered
/// against none, the plan's position is M3_2.t".

template <typename I, typename A>
concept Mon = requires {
  { I::munit() } -> std::convertible_to<A>;
  { I::mop(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<A>;
};

template <typename M>
concept SIG3 = requires {
  typename M::t;
  requires (requires {
    {
      M::d
    }
    -> std::convertible_to<typename M::t>;
  } || requires {
    {
      M::d()
    }
    -> std::convertible_to<typename M::t>;
  });
};

struct InstanceOpCoercionPosition {
  struct stream {
    // TYPES
    template <typename S0 = stream> struct SCons_ {
      uint64_t a0;
      S0 a1;
    };

    using SCons = SCons_<>;
    using variant_t = std::variant<SCons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    stream() {}

    explicit stream(SCons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit stream(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static stream scons(uint64_t a0, stream a1) {
      return stream(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, a0, std::move(a1)));
    }

    explicit stream(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static stream lazy_(F &&thunk) {
      return stream(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  struct mon_bool {
    static constexpr bool munit() { return false; }

    static constexpr bool mop(bool b1, bool b2) { return b1 || b2; }
  };

  static_assert(Mon<mon_bool, bool>);

  template <SIG3 E> struct F3 {};

  struct M3_1 {
    using t = List<uint64_t>;
    static inline const t d = List<uint64_t>::of({4, 11, 8, 4});
  };

  struct M3_2 {
    using t = bool;
    static inline const t d = true;
    static t op(bool u18, bool v19);
  };
};
