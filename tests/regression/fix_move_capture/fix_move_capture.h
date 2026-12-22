#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <utility>
#include <variant>

struct FixMoveCapture {
  /// BUG HYPOTHESIS: dead-after analysis vs fixpoint `&` capture.
  ///
  /// Crane's move tracking computes `dead_in_a` for let-bindings: a variable is
  /// "dead" after a let's RHS if it does not appear free in the continuation.
  /// It then generates `std::move(var)`.
  ///
  /// But `free_rels` only tracks DIRECT de Bruijn references. If a fixpoint
  /// captures a variable by `&` and the variable is later consumed by a
  /// let-binding (via a function that takes it by value), `free_rels` sees no
  /// direct reference in the continuation — so the variable is moved.
  ///
  /// The fixpoint's `&` reference then points to a moved-from shared_ptr
  /// (null). Calling the fixpoint dereferences null.
  struct mylist {
    // TYPES
    struct Mynil {};

    struct Mycons {
      uint64_t a0;
      std::shared_ptr<mylist> a1;
    };

    using variant_t = std::variant<Mynil, Mycons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mylist() {}

    explicit mylist(Mynil _v) : v_(_v) {}

    explicit mylist(Mycons _v) : v_(std::move(_v)) {}

    static mylist mynil() { return mylist(Mynil{}); }

    static mylist mycons(uint64_t a0, crane::shared_child_slot<mylist> a1) {
      return mylist(Mycons{a0, a1.take()});
    }

    static mylist of(std::initializer_list<uint64_t> xs) {
      mylist l = mylist::mynil();
      for (auto &x : std::views::reverse(xs)) {
        l = mylist::mycons(x, std::move(l));
      }
      return l;
    }

    // MANIPULATORS
    ~mylist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<mylist> {
        if (auto *_alt = std::get_if<Mycons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<mylist> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    mylist(const mylist &) = default;
    mylist &operator=(const mylist &) = default;
    mylist(mylist &&) = default;
    mylist &operator=(mylist &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
  static P mylist_rect(P mynil0, F &&mycons0, const mylist &m) {
    if (std::holds_alternative<mylist::Mynil>(m.v())) {
      return mynil0;
    }
    const auto &[n, m0] = std::get<mylist::Mycons>(m.v());
    return mycons0(n, *m0, mylist_rect<P>(std::move(mynil0), mycons0, *m0));
  }

  template <typename P, typename F>
  static P mylist_rec(P mynil0, F &&mycons0, const mylist &m) {
    return mylist_rect<P>(std::move(mynil0), mycons0, m);
  }

  static uint64_t length(const mylist &l);
  static uint64_t sum(const mylist &l);
  /// `FixMoveCapture::dup_head` stores @p l in the constructor → @p l escapes →
  /// owned. This means the caller passes @p l by value (move semantics).
  static mylist dup_head(const mylist &l);
  /// `f l`: defines a local fixpoint `go` that captures @p l by `&`. Then
  /// `let t := dup_head l in ...`:
  /// - `FixMoveCapture::dup_head` takes @p l by value (owned, because @p l
  /// escapes in its body)
  /// - Crane sees that @p l (dead_in_a) is not free in continuation
  /// `g 3 + length t`
  /// - Generates `dup_head(std::move(l))`
  /// - @p l is now null in caller scope
  /// - `g(3)` calls fixpoint, which accesses @p l via `&` → null → CRASH
  static uint64_t f(const mylist &l);
  static inline const uint64_t test1 = f(mylist::of({10, 20, 30}));
  /// Even simpler: use the fixpoint, then pass @p l to a consuming function.
  /// The addition's evaluation order is unspecified in C++, so we use a
  /// let-binding to force the order.
  static uint64_t f2(const mylist &l);
  static inline const uint64_t test2 =
      f2(mylist::mycons(5, mylist::mycons(15, mylist::mynil())));
};
