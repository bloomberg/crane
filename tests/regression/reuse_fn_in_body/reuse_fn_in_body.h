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

struct ReuseFnInBody {
  /// `mycons` first so reuse picks it (variant index 0).
  struct mylist {
    // TYPES
    struct Mycons {
      uint64_t a0;
      std::shared_ptr<mylist> a1;
    };

    struct Mynil {};

    using variant_t = std::variant<Mycons, Mynil>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mylist() {}

    explicit mylist(Mycons _v) : v_(std::move(_v)) {}

    explicit mylist(Mynil _v) : v_(_v) {}

    static mylist mycons(uint64_t a0, crane::shared_child_slot<mylist> a1) {
      return mylist(Mycons{a0, a1.take()});
    }

    static mylist mynil() { return mylist(Mynil{}); }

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
  static P mylist_rect(F &&mycons0, P mynil0, const mylist &m) {
    if (std::holds_alternative<mylist::Mynil>(m.v())) {
      return mynil0;
    }
    const auto &[n, m0] = std::get<mylist::Mycons>(m.v());
    return mycons0(n, *m0, mylist_rect<P>(mycons0, std::move(mynil0), *m0));
  }

  template <typename P, typename F>
  static P mylist_rec(F &&mycons0, P mynil0, const mylist &m) {
    return mylist_rect<P>(mycons0, std::move(mynil0), m);
  }

  static uint64_t length(const mylist &l);
  static uint64_t sum(const mylist &l);
  /// BUG: reuse fires on the `mycons` branch. The body constructs
  /// `mycons (sum l + h) t` where @p l is the scrutinee.
  ///
  /// The reuse path does: auto h = std::move(_rf.d_a0); auto xs =
  /// std::move(_rf.d_a1); // _rf.d_a1 = nullptr _rf.d_a0 = sum(l) + h; //
  /// sum(l) accesses l.d_a1 = nullptr! _rf.d_a1 = xs; return l;
  ///
  /// `sum(l)` traverses @p l, hitting the null `d_a1` field. Dereferencing null
  /// shared_ptr → CRASH.
  ///
  /// This is similar to `reuse_use_after_move` but the scrutinee is used
  /// through a DIFFERENT function (`ReuseFnInBody::sum` instead of
  /// `ReuseFnInBody::length`) AND combined with a pattern variable in an
  /// arithmetic expression.
  static mylist prefix_sum(const mylist &l, bool b);
  static inline const uint64_t test1 =
      sum(prefix_sum(mylist::of({1, 2, 3}), true));
  /// Original list: `1, 2, 3`. sum = 6. prefix_sum: head becomes sum(`1,2,3`) +
  /// 1 = 6 + 1 = 7, tail = `2, 3`. Result: `7, 2, 3`. sum = 12. BUG: sum(l)
  /// crashes because l's fields are moved.
  static inline const uint64_t test2 =
      sum(prefix_sum(mylist::mycons(10, mylist::mynil()), true));
};
