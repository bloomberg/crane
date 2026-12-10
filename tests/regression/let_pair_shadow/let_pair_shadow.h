#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <numeric>
#include <ranges>
#include <utility>
#include <variant>

struct LetPairShadow {
  /// BUG: Two sequential `let '(a, b) := f x` destructurings of COMPUTED pair
  /// results in the same scope both generate the C++ temporary name `_cs`. The
  /// second declaration shadows the first, producing invalid C++ (redefinition
  /// error).
  ///
  /// Root cause: the pair-destructuring temporary `_cs` is not uniquified per
  /// destructuring site. Each `let '(x, y) := expr` where `expr` is a function
  /// call emits: auto _cs = expr; const T\& x = _cs.first; const T\& y =
  /// _cs.second; When two such destructurings appear in sequence, the second
  /// `auto _cs = ...` collides with the first.
  ///
  /// Note: simple variable RHS (`let '(x,y) := p`) does NOT create a temporary
  /// — it accesses `p.first`/`p.second` directly. The bug only fires when the
  /// RHS is a computed expression (function call, constructor application,
  /// etc.).
  ///
  /// This is a codegen/compilation-failure bug.
  template <typename A> struct mylist {
    // TYPES
    struct Mynil {};

    struct Mycons {
      A a0;
      std::shared_ptr<mylist<A>> a1;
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

    static mylist<A> mynil() { return mylist<A>(Mynil{}); }

    static mylist<A> mycons(A a0, crane::shared_child_slot<mylist<A>> a1) {
      return mylist<A>(Mycons{std::move(a0), a1.take()});
    }

    static mylist<A> of(std::initializer_list<A> xs) {
      mylist<A> l = mylist<A>::mynil();
      for (auto &x : std::views::reverse(xs)) {
        l = mylist<A>::mycons(x, std::move(l));
      }
      return l;
    }

    // MANIPULATORS
    ~mylist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<mylist<A>> {
        if (auto *_alt = std::get_if<Mycons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<mylist<A>> _cur = _next(v_mut());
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

  template <typename A, typename P, typename F>
  static P mylist_rect(P mynil0, F &&mycons0, const mylist<A> &m) {
    if (std::holds_alternative<typename mylist<A>::Mynil>(m.v())) {
      return mynil0;
    }
    const auto &[a, m0] = std::get<typename mylist<A>::Mycons>(m.v());
    return mycons0(a, *m0, mylist_rect<A, P>(std::move(mynil0), mycons0, *m0));
  }

  template <typename A, typename P, typename F>
  static P mylist_rec(P mynil0, F &&mycons0, const mylist<A> &m) {
    return mylist_rect<A, P>(std::move(mynil0), mycons0, m);
  }

  static uint64_t mylist_sum(const mylist<uint64_t> &l);

  /// Pattern 1: `LetPairShadow::map_accum` — two sequential pair destructurings
  /// of function-call results in the same match branch.
  template <typename A, typename B, typename S, typename F>
  static std::pair<mylist<B>, S> map_accum(F &&f, const S &acc,
                                           const mylist<A> &l) {
    if (std::holds_alternative<typename mylist<A>::Mynil>(l.v())) {
      return std::make_pair(mylist<B>::mynil(), acc);
    }
    const auto &[x, xs] = std::get<typename mylist<A>::Mycons>(l.v());
    auto [new_acc, y] = f(acc, x);
    auto [rest, final_acc] = map_accum<A, B, S>(f, new_acc, *xs);
    return std::make_pair(mylist<B>::mycons(std::move(y), std::move(rest)),
                          std::move(final_acc));
  }

  /// test1: map_accum with running sum. f(acc, x) = (acc+x, acc). map_accum f 0
  /// `10,20,30` = (`0,10,30`, 60) sum(list) + acc = 40 + 60 = 100.
  static inline const uint64_t test1 = []() -> uint64_t {
    auto [l, acc] = map_accum<uint64_t, uint64_t, uint64_t>(
        [](uint64_t s, uint64_t x) { return std::make_pair(s + x, s); },
        0,
        mylist<uint64_t>::of({10, 20, 30}));
    return mylist_sum(l) + acc;
  }();
  /// Helper functions that return pairs (force temporary allocation).
  static std::pair<uint64_t, uint64_t> add_pair(uint64_t a, uint64_t b);
  static std::pair<uint64_t, uint64_t> sub_pair(uint64_t a, uint64_t b);
  /// Pattern 2: Two destructs of function-call results in top-level body.
  static uint64_t double_call_destruct(uint64_t a, uint64_t b, uint64_t c,
                                       uint64_t d);
  /// test2: add_pair 3 4 = (7, 12), sub_pair 10 3 = (7, 13) 7 + 12 + 7 + 13 =
  /// 39.
  static inline const uint64_t test2 = double_call_destruct(3, 4, 10, 3);
  /// Pattern 3: Three destructs of function-call results.
  static uint64_t triple_call_destruct(uint64_t a, uint64_t b, uint64_t c,
                                       uint64_t d, uint64_t e, uint64_t f);
  /// test3: add_pair 1 2 = (3,2), add_pair 3 4 = (7,12), add_pair 5 6 =
  /// (11,30). 3+2+7+12+11+30 = 65.
  static inline const uint64_t test3 = triple_call_destruct(1, 2, 3, 4, 5, 6);
};
