#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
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
    requires std::is_invocable_r_v<T1, F &, A &, T1 &&>
  T1 fold_right(F &&f, T1 a0) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right {
      A b;
    };

    using _frame = std::variant<_call, _after_fold_right>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = std::move(std::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, std::move(_result));
      }
    }
    return _result;
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

/// A type class parameterised over a type {i constructor} (`C : Type -> Type`).
/// Crane emits the instance's methods against the shared `List` type but erases
/// the element type, producing `List<std::any>` parameters where `List<Nat>` is
/// required, which corrupts the mapped `List` type itself.
template <typename I>
concept Container = requires {
  typename I::template C<crane::obj>;
  {
    I::template empty<crane::obj>()
  } -> std::convertible_to<typename I::template C<crane::obj>>;
  {
    I::template insert<crane::obj>(
        std::declval<crane::obj>(),
        std::declval<typename I::template C<crane::obj>>())
  } -> std::convertible_to<typename I::template C<crane::obj>>;
  {
    I::template toList<crane::obj>(
        std::declval<typename I::template C<crane::obj>>())
  } -> std::convertible_to<List<crane::obj>>;
};

struct HktClassParam {
  template <Container ContainerI, typename A>
  static typename ContainerI::template C<A> empty() {
    return ContainerI::template empty<A>();
  }

  template <Container ContainerI, typename A>
  static typename ContainerI::template C<A>
  insert(const A &x, typename ContainerI::template C<A> x0) {
    return ContainerI::template insert<A>(x, std::move(x0));
  }

  template <Container ContainerI, typename A>
  static List<A> toList(typename ContainerI::template C<A> x) {
    return ContainerI::template toList<A>(std::move(x));
  }

  struct ListContainer {
    template <typename A0> using C = List<A0>;

    template <typename A0> static List<A0> empty() { return List<A0>::nil(); }

    template <typename A0> static List<A0> insert(A0 x, List<A0> xs) {
      return List<A0>::cons(std::move(x), std::move(xs));
    }

    template <typename A0> static List<A0> toList(List<A0> xs) { return xs; }
  };

  static_assert(Container<ListContainer>);

  template <Container ContainerI>
  static typename ContainerI::template C<uint64_t>
  build(const List<uint64_t> &l) {
    return l.template fold_right<typename ContainerI::template C<uint64_t>>(
        [](uint64_t n, typename ContainerI::template C<uint64_t> acc) {
          return ContainerI::template insert<uint64_t>(n, std::move(acc));
        },
        ContainerI::template empty<uint64_t>());
  }

  static uint64_t run(uint64_t k);
};
