#pragma once
/// @file
/// Found by Ephyra round 23 (a probe extending the generator to modules
/// and `Crane Bake`). `Crane Bake` of <tt>FN\.vals</tt>, a constant of a
/// functor
/// application `Module FN := F N`, and of <tt>GN\.vals</tt> through an alias of
/// one.
/// Expected: either `vals` is baked or `Crane Bake` refuses it with a
/// <tt>Crane Bake: \.\.\.</tt> diagnostic, as the Reference Manual says it does
/// for a
/// constant inside a functor; `total = 18` either way.
/// Fixed: the check accepted it (it is not syntactically inside a
/// functor), but the extraction prints `FN` as `using FN = F<N>;` and
/// `vals` as a member of the template `F` that the bake driver never
/// instantiates, so no root was registered: "Crane Bake: the bake driver
/// failed (exit code 2): crane::bake: usage: \<out\> \<symbol\> \<prefix\>,
/// with
/// a root". An image cannot initialise one instantiation's member, so the
/// check now refuses a constant declared in a functor application
/// (following aliases), and `total` is computed at startup.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

template <typename A> struct List;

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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const List<A> *_loop_self = this;
    T1 _loop_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return _loop_a0;
      } else {
        const auto &[a1, a2] = std::get<typename List<A>::Cons>(_sv.v());
        _loop_self = crane_raw(a2);
        _loop_a0 = f(std::move(_loop_a0), a1);
      }
    }
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0, a1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a0), nullptr);
        List<T1> &_node =
            (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
        _loop_self = crane_raw(a1);
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct ListDef {
  template <typename T1> static List<T1> repeat(const T1 &x, uint64_t n);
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
          List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(
                  UINT64_C(2),
                  List<uint64_t>::cons(UINT64_C(3),
                                       List<uint64_t>::nil())))
              .template map<typename X::t>(X::mk);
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

template <typename T1> List<T1> ListDef::repeat(const T1 &x, uint64_t n) {
  if (n <= 0) {
    return List<T1>::nil();
  }
  uint64_t k = n - 1;
  return List<T1>::cons(x, ListDef::template repeat<T1>(x, k));
}
