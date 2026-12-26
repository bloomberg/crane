#pragma once
/// @file
/// Crane bug: a rank-2 callback whose type mentions a type family, passed to a
/// callee that keeps it as a `crane::fn` -- here because a local fixpoint
/// captures it -- gets an adapter of the wrong signature, and the callee's body
/// casts the callback's result to the wrong type.
/// - `both` declares `g` as `crane::fn<T1(crane::obj, List<crane::obj>, T1)>`,
/// erased only where the family is; the caller builds the fully erased
/// `crane_erase_fn<crane::obj>` adapter, a
/// `crane::fn<crane::obj(crane::obj, crane::obj, crane::obj)>`, which does not
/// convert: "no matching function for call to 'both'".
/// - Inside `both`, the local fixpoint casts `g`'s result to the enclosing
/// function's return type `std::pair<T1, T1>` rather than to the fixpoint's own
/// `T1`. A callee that deduces the callback works
/// (`regression/rank2_family_argument_adapter`).

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <stdexcept>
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

struct Rank2CallbackKeptAsFn {
  template <typename P, typename A>
  static std::pair<P, P>
  both(const P &f, const std::type_identity_t<
                       crane::fn<P(crane::obj, List<crane::obj>, P)>> &g,
       const List<A> &l) {
    auto f0_impl = [&](auto &_self_f0, const List<A> &m) -> P {
      if (std::holds_alternative<typename List<A>::Nil>(m.v())) {
        return f;
      }
      const auto &[x, t] = std::get<typename List<A>::Cons>(m.v());
      return crane_any_cast<P>(g(x, *t, _self_f0(_self_f0, *t)));
    };
    auto f0 = [&](const List<A> &m) -> P { return f0_impl(f0_impl, m); };
    return std::make_pair(f0(l), f0(l));
  }

  template <typename A> static uint64_t len(const List<A> &l) {
    // Built on the first call and immortal: every thread reads it without
    // touching its counts.
    static const auto erased_fn = crane::immortal(crane_erase_fn<uint64_t>(
        [](crane::obj, List<crane::obj>, uint64_t k) { return k + 1; }));
    return both<uint64_t, A>(
        []() { return UINT64_C(0); }(),
        erased_fn,
        l)
        .first;
  }

  static inline const uint64_t result =
      len<bool>(List<bool>::of({true, false, true}));
};
