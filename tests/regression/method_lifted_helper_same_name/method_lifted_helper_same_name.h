#pragma once
/// @file
/// Two methods of an eponymous record each lift a polymorphic local
/// fixpoint bound to `len` out of their bodies.  A method body has no
/// declaration recorded as the origin of the helpers it lifts, and a
/// helper was keyed by its origin and the name of its binder, so the two
/// were one helper: `doubled` called `total`'s `len` and counted each
/// element once.

#include "crane_fn.h"
#include "obj.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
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
};

struct MethodLiftedHelperSameName {
  struct Bag {
    List<uint64_t> nats;
    List<bool> flags;

    template <typename T1> static uint64_t anon_crane_len(const List<T1> xs) {
      if (std::holds_alternative<typename List<T1>::Nil>(xs.v())) {
        return 0;
      } else {
        const auto &[_, a1] = std::get<typename List<T1>::Cons>(xs.v());
        return (anon_crane_len<T1>(*a1) + 1);
      }
    }

    template <typename T1> static uint64_t anon_crane_len_1(const List<T1> xs) {
      if (std::holds_alternative<typename List<T1>::Nil>(xs.v())) {
        return 0;
      } else {
        const auto &[_, a1] = std::get<typename List<T1>::Cons>(xs.v());
        return ((anon_crane_len_1<T1>(*a1) + 1) + 1);
      }
    }

    uint64_t total() const {
      return anon_crane_len(this->nats) + anon_crane_len(this->flags);
    }

    uint64_t doubled() const {
      return anon_crane_len_1(this->nats) + anon_crane_len_1(this->flags);
    }
  };

  static inline const Bag sample = Bag{List<uint64_t>::cons(
      UINT64_C(1), List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())),
                                       List<bool>::cons(true,
                                                        List<bool>::nil())};
  static inline const uint64_t t1 = sample.total();
  static inline const uint64_t t2 = sample.doubled();
};
