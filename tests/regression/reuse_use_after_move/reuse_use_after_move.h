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

struct ReuseUseAfterMove {
  /// Define mycons FIRST so it gets variant index 0. This is critical: the
  /// reuse optimization picks `List.hd reuse_candidates`, i.e. the first
  /// constructor branch with a matching tail constructor. By putting mycons at
  /// index 0, the reuse optimization fires on the mycons branch instead of
  /// skipping to the no-op mynil branch.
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
  /// BUG: The reuse optimization fires because:
  /// 1. @p l escapes in the `else` branch (returned in tail position) -\>
  /// `infer_owned_params` marks @p l as owned (pass by value)
  /// 2. The mycons branch has tail constructor `mycons` with arity 2 = 2 -\>
  /// `find_reuse_candidates` finds it as a candidate
  /// 3. mycons is at index 0 -\> `List.hd` picks it
  /// 4. At runtime, `use_count() == 1` holds for fresh values
  ///
  /// The reuse branch does: auto x = std::move(_rf.d_a0); // unsigned int,
  /// trivial auto xs = std::move(_rf.d_a1); // shared_ptr -\> NULL _rf.d_a0 =
  /// length(l); // length accesses l.d_a1 which is NULL! _rf.d_a1 = xs; //
  /// restore xs return l;
  ///
  /// `length(l)` traverses @p l, hitting the null `d_a1` field. Dereferencing
  /// null shared_ptr -\> CRASH.
  static mylist rewrite_head(const mylist &l, bool b);
  /// test1: rewrite_head on `1, 2, 3` with true. Expected: length `1,2,3` = 3,
  /// so result = `3, 2, 3`. Bug: null dereference inside length.
  static inline const uint64_t test1 = []() {
    auto &&_sv = rewrite_head(mylist::of({1, 2, 3}), true);
    if (std::holds_alternative<mylist::Mynil>(_sv.v())) {
      return UINT64_C(999);
    } else {
      const auto &[x, _] = std::get<mylist::Mycons>(_sv.v());
      return x;
    }
  }();
  /// test2: Use sum instead of length — same bug pattern.
  static mylist rewrite_head_sum(const mylist &l, bool b);
  static inline const uint64_t test2 = []() {
    auto &&_sv = rewrite_head_sum(mylist::of({10, 20, 30}), true);
    if (std::holds_alternative<mylist::Mynil>(_sv.v())) {
      return UINT64_C(999);
    } else {
      const auto &[x, _] = std::get<mylist::Mycons>(_sv.v());
      return x;
    }
  }();
};
