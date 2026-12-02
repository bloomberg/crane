#pragma once
/// @file
/// Found by Ephyra round 28. A list of lists of two-argument functions,
/// `list (list (bool -> nat -> nat))`, given to `nth_or` whose result is
/// `hd_or`'s list, the `hd_or` call partially applied as `map`'s function (so
/// the element type is instantiated as `bool -> (nat -> nat)`). `nth_or` kept
/// its type argument flat, `List<crane::fn<uint64_t(bool, uint64_t)>>`, though
/// its result went where `hd_or` takes the curried list: the expected type was
/// compared with the type argument with namespace qualifiers in the way. The
/// typed-fit check found the argument, built curried, in the flat slot
/// (argument, convert); the C++ compiled through a `crane_convert` and was
/// right.
///
/// Fixed: a type argument takes its expected result's grouping whatever
/// namespaces the two are written in (`Calls.regroup_by_expected`,
/// `Cpp_ir.Types.same_arrows_unqualified`, `Cpp_ir.Types.regroup_as`).

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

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
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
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
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a), nullptr);
        List<T1> &_node =
            _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct NestedListFnSlotFit {
  template <typename A> static A hd_or(A d, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    } else {
      const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
      return x;
    }
  }

  template <typename A> static A nth_or(const List<A> &l, uint64_t n, A d) {
    return ListDef::nth<A>(n, l, std::move(d));
  }

  static inline const uint64_t result = []() {
    return List<bool>::cons(
        true,
        List<bool>::cons(false,
                         List<bool>::cons(true,
                                          List<bool>::nil())))
               .template map<crane::fn<uint64_t(uint64_t)>>(hd_or<
        crane::fn<crane::fn<uint64_t(uint64_t)>(bool)>>(
        [](bool b) {
          return [=](uint64_t n) -> uint64_t {
            if (b) {
              return n;
            } else {
              return 1;
            }
          };
        },
        nth_or<List<crane::fn<crane::fn<uint64_t(uint64_t)>(bool)>>>(
            List<List<crane::fn<crane::fn<uint64_t(uint64_t)>(bool)>>>::nil(),
            0,
            List<crane::fn<crane::fn<uint64_t(uint64_t)>(bool)>>::nil())))
               .template fold_left<uint64_t>(
        [](uint64_t a, const crane::fn<uint64_t(uint64_t)> &f) {
          return a + f(UINT64_C(6));
        },
        UINT64_C(0));
  }();
};

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  if (n == 0) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
      return x;
    }
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    } else {
      const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
      return nth<A>(m, *l_, std::move(default_));
    }
  }
}
