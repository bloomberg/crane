#pragma once
/// @file
/// Ephyra round 43 (default): `pick true f g` applied to
/// `if sumbool_of_bool true then hd_or 0 (map (fun _ : st nat => 0) [..]) else 0`,
/// with `f`, `g` functions of type `nat -> Z`. Specialize's reduction of `map`
/// on its list constructor binds the list's tail by a `let`, so `hd_or`'s
/// argument is lowered as statements with a destination. The conditional, an
/// argument past `pick`'s own, was lowered at the slot of the whole call, of
/// type `Z`, which `hd_or`'s call took as its expected result: `list Z` for the
/// destination of a `list nat` (typed fit, destination unrelated). An excess
/// argument is now lowered at the codomain's domain it is passed at. Expected:
/// `t` is 0.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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

struct ReducedPickListSlotType {
  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename A> static st<A> sret(A a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  template <typename A> static A pick(bool b, A x, A y) {
    if (b) {
      return x;
    }
    return y;
  }

  template <typename A> static A hd_or(A d, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  }

  static inline const uint64_t t = []() {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto pick_1 =
        crane::immortal(pick<crane::fn<int64_t(uint64_t)>>(
            true,
            [](uint64_t) { return INT64_C(0); },
            [](uint64_t) { return INT64_C(0); }));
    int64_t w50 = pick_1(true ? hd_or<uint64_t>(0, []() {
      List<st<uint64_t>> l = List<st<uint64_t>>::cons(
          sret<uint64_t>(0),
          List<st<uint64_t>>::cons(sret<uint64_t>(0),
                                   List<st<uint64_t>>::nil()));
      return List<uint64_t>::cons(
          0,
          l.template map<uint64_t>([](st<uint64_t>) { return UINT64_C(0); }));
    }()) : 0);
    int64_t abs1 =
        w50 < 0 ? static_cast<int64_t>(-static_cast<uint64_t>(w50)) : w50;
    return static_cast<uint64_t>(abs1 < 0 ? 0 : abs1) * 2 +
           (w50 < 0 ? UINT64_C(1) : UINT64_C(0));
  }();
};
