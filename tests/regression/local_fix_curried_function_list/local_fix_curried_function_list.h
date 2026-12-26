#pragma once
/// @file
/// A local fixpoint returning a list of functions of a function type,
/// `list ((nat -> bool) -> (nat -> bool))`, called where `hd_or` takes the
/// list: the fixpoint's lambda is declared at the type with the elements'
/// arrows flattened, `List<fn<bool(fn<bool(nat)>, nat)>>`, while `hd_or` is
/// instantiated at the curried element type the slot of its result writes,
/// `fn<fn<bool(nat)>(fn<bool(nat)>)>` (typed fit, argument convert; no matching
/// function for call to 'hd_or' without the check). The fixpoint's result is
/// now read at the parameter as the call groups it, through `crane_convert`.
/// Ephyra round 43. Expected: `t` is 1.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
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

  template <typename U>
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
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
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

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
};

struct LocalFixCurriedFunctionList {
  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  template <typename A> static A hd_or(A d, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  }

  static inline const uint64_t t = []() -> uint64_t {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto twice_1 = crane::immortal(twice<crane::fn<bool(uint64_t)>>(
        hd_or<crane::fn<crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>>(
            [](crane::fn<bool(uint64_t)> y) { return y; },
            crane_convert<
                List<crane::fn<
                    crane::fn<bool(uint64_t)>(crane::fn<bool(uint64_t)>)>>>([&]() {
              auto go = [&](const List<uint64_t> &l,
                            List<crane::fn<
                                bool(crane::fn<bool(uint64_t)>,
                                     uint64_t)>> acc)
                  -> List<crane::fn<bool(crane::fn<bool(uint64_t)>, uint64_t)>> {
                const List<uint64_t> *cur_l = &l;
                while (const auto *c =
                           std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
                  const auto &[_, r] = *c;
                  cur_l = r.get();
                }
                return acc;
              };
              return go(List<uint64_t>::nil(),
                        List<crane::fn<
                            bool(crane::fn<bool(uint64_t)>, uint64_t)>>::nil());
            }())),
        [](uint64_t) { return true; }));
    if (twice_1(UINT64_C(3))) {
      return 1;
    } else {
      return 2;
    }
  }();
};
