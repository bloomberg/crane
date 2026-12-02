#pragma once
/// @file
/// A pair or option of functor-abstract components, matched and its components
/// handed to the components' own functions, is a borrowed parameter. The
/// components' copy cost is unknown (`A.t` may be a list), so the pair is lent
/// by const reference, as an `A.t` alone is, and is not copied whole into the
/// call. A pair of components known to copy for free stays by value.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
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
};

enum class Comparison { EQ, LT, GT };
template <typename M>
concept Cmp = requires {
  typename M::t;
  {
    M::compare(std::declval<typename M::t>(), std::declval<typename M::t>())
  } -> std::same_as<Comparison>;
};

struct PairAbstractComponentsByReference {
  template <Cmp A, Cmp B> struct PairCmp {
    using t = std::pair<typename A::t, typename B::t>;

    static Comparison
    compare(const std::pair<typename A::t, typename B::t> &x,
            const std::pair<typename A::t, typename B::t> &y) {
      const auto &[a, b] = x;
      const auto &[a_, b_] = y;
      switch (A::compare(a, a_)) {
      case Comparison::EQ: {
        return B::compare(b, b_);
      }
      case Comparison::LT: {
        return Comparison::LT;
      }
      case Comparison::GT: {
        return Comparison::GT;
      }
      default:
        std::unreachable();
      }
    }

    static bool eqb(const std::pair<typename A::t, typename B::t> &x,
                    const std::pair<typename A::t, typename B::t> &y) {
      switch (compare(x, y)) {
      case Comparison::EQ: {
        return true;
      }
      default: {
        return false;
      }
      }
    }
  };

  template <Cmp A> struct OptCmp {
    using t = std::optional<typename A::t>;

    static Comparison compare(const std::optional<typename A::t> &x,
                              const std::optional<typename A::t> &y) {
      if (x.has_value()) {
        const typename A::t &a = *x;
        if (y.has_value()) {
          const typename A::t &a_ = *y;
          return A::compare(a, a_);
        }
        return Comparison::GT;
      }
      if (y.has_value()) {
        return Comparison::LT;
      }
      return Comparison::EQ;
    }
  };

  struct NatListCmp {
    using t = List<uint64_t>;
    static Comparison compare(const List<uint64_t> &x, const List<uint64_t> &y);
  };

  struct NatCmp {
    using t = uint64_t;
    static Comparison compare(uint64_t n, uint64_t m);
  };

  using P = PairCmp<NatListCmp, NatCmp>;
  using O = OptCmp<NatListCmp>;
  static uint64_t sum_pair(std::pair<uint64_t, uint64_t> p);
  static inline const Comparison test_pair = P::compare(
      std::make_pair(
          List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())),
          UINT64_C(3)),
      std::make_pair(
          List<uint64_t>::cons(
              UINT64_C(1),
              List<uint64_t>::cons(UINT64_C(2), List<uint64_t>::nil())),
          UINT64_C(4)));
  static inline const Comparison test_opt = O::compare(
      std::make_optional<List<uint64_t>>(
          List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil())),
      std::make_optional<List<uint64_t>>(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(UINT64_C(0), List<uint64_t>::nil()))));
};
