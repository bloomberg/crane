#pragma once
/// @file
/// Found by Ephyra round 23 (a probe extending the generator to modules and
/// `Crane Bake`). `Crane Bake` of `FN.vals`, a constant of a functor
/// application `Module FN := F N`, and of `GN.vals` through an alias of one.
/// Expected: either `vals` is baked or `Crane Bake` refuses it with a
/// `Crane Bake: ...` diagnostic, as the Reference Manual says it does for a
/// constant inside a functor; `total = 18` either way. Fixed: the check
/// accepted it (it is not syntactically inside a functor), but the extraction
/// prints `FN` as `using FN = F<N>;` and `vals` as a member of the template `F`
/// that the bake driver never instantiates, so no root was registered: "Crane
/// Bake: the bake driver failed (exit code 2): crane::bake: usage: \<out\>
/// \<symbol\> \<prefix\>, with a root". An image cannot initialise one
/// instantiation's member, so the check now refuses a constant declared in a
/// functor application (following aliases), and `total` is computed at startup.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <type_traits>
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct ListDef {
  template <typename A> static List<A> repeat(const A &x, uint64_t n);
};

template <typename M>
concept T = requires {
  typename M::t;
  { M::mk(std::declval<uint64_t>()) } -> std::same_as<typename M::t>;
  { M::obs(std::declval<typename M::t>()) } -> std::same_as<uint64_t>;
};

struct BakeFunctorApplicationConstant {
  struct N {
    using t = List<uint64_t>;
    static t mk(uint64_t n);
    static uint64_t obs(const List<uint64_t> &x);
  };

  template <T X> struct F {
    static const List<typename X::t> &vals() {
      static const List<typename X::t> v =
          List<uint64_t>::of({1, 2, 3}).template map<typename X::t>(X::mk);
      return v;
    }

    static const uint64_t &total() {
      static const uint64_t v = vals().template fold_left<uint64_t>(
          [](uint64_t a, typename X::t v) { return a + X::obs(std::move(v)); },
          UINT64_C(0));
      return v;
    }
  };

  using FN = F<N>;
  using GN = FN;
  static inline const uint64_t total = FN::total();
};

template <typename A> List<A> ListDef::repeat(const A &x, uint64_t n) {
  if (n == 0) {
    return List<A>::nil();
  }
  uint64_t k = n - 1;
  return List<A>::cons(x, repeat<A>(x, k));
}
