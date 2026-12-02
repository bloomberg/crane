#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct List {
  /// Polymorphic lists and some operations
  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a;
      std::shared_ptr<typename List::template list<A>> l;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    list() {}

    explicit list(Nil _v) : v_(_v) {}

    explicit list(Cons _v) : v_(std::move(_v)) {}

    static typename List::template list<A> nil() {
      return typename List::template list<A>(Nil{});
    }

    static typename List::template list<A>
    cons(A a, crane::shared_child_slot<typename List::template list<A>> l) {
      return typename List::template list<A>(Cons{std::move(a), l.take()});
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v)
          -> std::shared_ptr<typename List::template list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->l);
          }
        }
        return nullptr;
      };
      std::shared_ptr<typename List::template list<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    list(const list &) = default;
    list &operator=(const list &) = default;
    list(list &&) = default;
    list &operator=(list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A>
  static std::optional<A> nth_error(const List::list<A> &l, uint64_t n);
};

/// Using `nth_error` on a `list (nat -> nat)` instantiates the
/// erasure-converting `List` constructor, whose body names the source
/// instantiation's constructor structs. Because `list` is not merged into its
/// `List` wrapper struct, those names are dependent and must be spelled
/// `typename List::template list<_U>::Nil`.
struct ListErasureCtorTypename {
  static std::optional<crane::fn<uint64_t(uint64_t)>> pick(uint64_t n);
  static inline const uint64_t go = []() -> uint64_t {
    auto _cs = pick(1);
    if (_cs.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *_cs;
      return f(UINT64_C(21));
    } else {
      return 0;
    }
  }();
};

template <typename A>
std::optional<A> List::nth_error(const List::list<A> &l, uint64_t n) {
  if (n == 0) {
    if (std::holds_alternative<typename List::list<A>::Nil>(l.v())) {
      return std::optional<A>();
    } else {
      const auto &[x, _] = std::get<typename List::list<A>::Cons>(l.v());
      return std::make_optional<A>(x);
    }
  } else {
    uint64_t n0 = n - 1;
    if (std::holds_alternative<typename List::list<A>::Nil>(l.v())) {
      return std::optional<A>();
    } else {
      const auto &[_, l_] = std::get<typename List::list<A>::Cons>(l.v());
      return nth_error<A>(*l_, n0);
    }
  }
}
