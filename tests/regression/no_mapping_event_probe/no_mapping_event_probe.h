#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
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
};

struct NoMappingEventProbe {
  struct reproE {
    // TYPES
    struct Hidden {
      uint64_t a0;
      uint64_t a1;
    };

    struct Revealed {
      uint64_t a0;
      uint64_t a1;
    };

    using variant_t = std::variant<Hidden, Revealed>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    reproE() {}

    explicit reproE(Hidden _v) : v_(std::move(_v)) {}

    explicit reproE(Revealed _v) : v_(std::move(_v)) {}

    static reproE hidden(uint64_t a0, uint64_t a1) {
      return reproE(Hidden{a0, a1});
    }

    static reproE revealed(uint64_t a0, uint64_t a1) {
      return reproE(Revealed{a0, a1});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &,
                                   const uint64_t &> &&
             std::is_invocable_r_v<P, G &, const uint64_t &, const uint64_t &>
  static P reproE_rect(F &&hidden, G &&revealed, const reproE &r) {
    if (std::holds_alternative<reproE::Hidden>(r.v())) {
      const auto &[n, n0] = std::get<reproE::Hidden>(r.v());
      return hidden(n, n0);
    } else {
      const auto &[n, n0] = std::get<reproE::Revealed>(r.v());
      return revealed(n, n0);
    }
  }

  template <typename P, typename F, typename G>
  static P reproE_rec(F &&hidden, G &&revealed, const reproE &r) {
    return reproE_rect<P>(hidden, revealed, r);
  }

  static constexpr uint64_t cell_size = 42;
  static void draw_hidden_tile(uint64_t x, uint64_t y);
  static void draw_revealed_tile(uint64_t x, uint64_t y);
  static void loop(uint64_t x, uint64_t y, const List<bool> &cells);
};
