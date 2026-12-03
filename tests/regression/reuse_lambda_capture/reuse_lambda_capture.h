#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <type_traits>
#include <utility>
#include <variant>

struct ReuseLambdaCapture {
  /// Define `mycons` FIRST so it gets variant index 0. The reuse optimization
  /// picks `List.hd reuse_candidates`, i.e. the first constructor branch with a
  /// matching tail constructor. By putting `mycons` at index 0, reuse fires on
  /// the `mycons` branch.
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

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, const uint64_t &>
  static mylist map(F &&f, const mylist &l) {
    if (std::holds_alternative<mylist::Mynil>(l.v())) {
      return mylist::mynil();
    }
    const auto &[h, t] = std::get<mylist::Mycons>(l.v());
    return mylist::mycons(f(h), map(f, *t));
  }

  /// BUG: reuse fires, then `length l` inside the lambda accesses moved-from
  /// fields of @p l.
  ///
  /// The reuse path does: auto x = std::move(_rf.d_a0); auto xs =
  /// std::move(_rf.d_a1); // _rf.d_a1 is now null _rf.d_a0 = x + 1; _rf.d_a1 =
  /// map(lambda, xs); // lambda calls length(l) // l is the same object as _rf
  /// // l.d_a1 is null -\> crash return _rf;
  static mylist add_length_to_each(const mylist &l, bool b);
  static inline const uint64_t test1 =
      length(add_length_to_each(mylist::of({10, 20, 30}), true));
  /// Expected: map adds length(original list)=3 to each tail element. Original:
  /// `10, 20, 30` Result: `11, 23, 33` (h+1=11, 20+3=23, 30+3=33) Length = 3.
  static inline const uint64_t test2 = []() {
    auto &&_sv = add_length_to_each(
        mylist::mycons(5, mylist::mycons(6, mylist::mynil())), true);
    if (std::holds_alternative<mylist::Mynil>(_sv.v())) {
      return UINT64_C(999);
    } else {
      const auto &[h, _] = std::get<mylist::Mycons>(_sv.v());
      return h;
    }
  }();
};
