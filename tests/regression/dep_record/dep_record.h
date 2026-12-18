#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <concepts>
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
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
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
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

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

template <typename I>
concept Magma = requires {
  typename I::carrier;
  {
    I::op(std::declval<typename I::carrier>(),
          std::declval<typename I::carrier>())
  } -> std::convertible_to<typename I::carrier>;
};
template <typename I>
concept Monoid = requires {
  typename I::m_carrier;
  {
    I::m_op(std::declval<typename I::m_carrier>(),
            std::declval<typename I::m_carrier>())
  } -> std::convertible_to<typename I::m_carrier>;
} && (requires {
  {
    I::m_id()
  }
  -> std::convertible_to<typename I::m_carrier>;
} || requires {
  {
    I::m_id
  }
  -> std::convertible_to<typename I::m_carrier>;
});

struct DepRecord {
  using carrier = crane::obj;

  struct nat_magma {
    using carrier = uint64_t;

    static constexpr uint64_t op(uint64_t n, uint64_t m) { return n + m; }
  };

  static_assert(Magma<nat_magma>);

  struct bool_magma {
    using carrier = bool;

    static constexpr bool op(bool b1, bool b2) { return b1 && b2; }
  };

  static_assert(Magma<bool_magma>);
  using m_carrier = crane::obj;

  struct nat_monoid {
    using m_carrier = uint64_t;

    static constexpr uint64_t m_op(uint64_t n, uint64_t m) { return n + m; }

    static constexpr uint64_t m_id() { return 0; }
  };

  static_assert(Monoid<nat_monoid>);

  struct nat_mul_monoid {
    using m_carrier = uint64_t;

    static constexpr uint64_t m_op(uint64_t n, uint64_t m) { return n * m; }

    static constexpr uint64_t m_id() { return 1; }
  };

  static_assert(Monoid<nat_mul_monoid>);

  template <Monoid MonoidI>
  static typename MonoidI::m_carrier
  mfold(const List<typename MonoidI::m_carrier> &l) {
    if (std::holds_alternative<typename List<typename MonoidI::m_carrier>::Nil>(
            l.v())) {
      return MonoidI::m_id();
    }
    const auto &[x, rest] =
        std::get<typename List<typename MonoidI::m_carrier>::Cons>(l.v());
    return MonoidI::m_op(x, mfold<MonoidI>(*rest));
  }

  static inline const uint64_t test_fold_add = crane::any_cast<uint64_t>(
      mfold<nat_monoid>(List<uint64_t>::of({1, 2, 3, 4})));
  static inline const uint64_t test_fold_mul = crane::any_cast<uint64_t>(
      mfold<nat_mul_monoid>(List<uint64_t>::of({2, 3, 4})));
  enum class Tag { TNAT, TBOOL };

  template <typename P> static P tag_rect(P tNat, P tBool, Tag t) {
    switch (t) {
    case Tag::TNAT: {
      return tNat;
    }
    case Tag::TBOOL: {
      return tBool;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P tag_rec(P tNat, P tBool, Tag t) {
    return tag_rect<P>(std::move(tNat), std::move(tBool), t);
  }

  using tag_type = crane::obj;

  struct Tagged {
    Tag the_tag;
    tag_type the_value;
  };

  static inline const Tagged tagged_nat = Tagged{Tag::TNAT, UINT64_C(42)};
  static inline const Tagged tagged_bool = Tagged{Tag::TBOOL, true};
};
