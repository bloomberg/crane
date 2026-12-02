#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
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
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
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
    requires std::is_invocable_r_v<T1, F0 &, A &, T1 &&>
  T1 fold_right(F0 &&f, T1 a0) const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of fold_right.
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
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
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
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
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
    template <typename CraneA0> using C = List<CraneA0>;

    template <typename CraneA0> static List<CraneA0> empty() {
      return List<CraneA0>::nil();
    }

    template <typename CraneA0>
    static List<CraneA0> insert(CraneA0 x, List<CraneA0> xs) {
      return List<CraneA0>::cons(std::move(x), std::move(xs));
    }

    template <typename CraneA0> static List<CraneA0> toList(List<CraneA0> xs) {
      return xs;
    }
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
