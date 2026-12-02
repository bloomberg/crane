#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct ClosureMapEscape {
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

  template <typename A, typename P, typename F1>
  static P mylist_rect(P f, F1 &&f0, const mylist<A> &m) {
    if (std::holds_alternative<typename mylist<A>::Mynil>(m.v())) {
      return f;
    } else {
      const auto &[y, m0] = std::get<typename mylist<A>::Mycons>(m.v());
      return f0(y, *m0, mylist_rect<A, P>(std::move(f), f0, *m0));
    }
  }

  template <typename A, typename P, typename F1>
  static P mylist_rec(P f, F1 &&f0, const mylist<A> &m) {
    return mylist_rect<A, P>(std::move(f), f0, m);
  }

  /// Build a list of closures from a list of nats using LOCAL FIXPOINTS. Each
  /// recursive call creates a fixpoint `add` that captures the pattern variable
  /// `h` from the match.
  ///
  /// BUG: Each local fixpoint uses `&` capture. The pattern variable `h` is a
  /// local binding within the match IIFE. The fixpoint is stored in `mycons` (a
  /// constructor), so `return_captures_by_value` does NOT apply. After the
  /// match, `h` goes out of scope, and the closure references dangling memory.
  ///
  /// Difference from fix_escape_match: uses a USER-DEFINED list type (not
  /// stdlib option), and the fixpoints are built RECURSIVELY from list elements
  /// (not a single fixpoint).
  static mylist<crane::fn<uint64_t(uint64_t)>>
  map_to_adders(const mylist<uint64_t> &l);
  static uint64_t apply_first(const mylist<crane::fn<uint64_t(uint64_t)>> &fns,
                              uint64_t arg);
  static uint64_t sum_apply(const mylist<crane::fn<uint64_t(uint64_t)>> &fns,
                            uint64_t arg);
  /// test1: map_to_adders `10, 20, 30`, apply first to 5. add(5) where add(x) =
  /// x + 10. So 10 + 5 = 15. Bug: h=10 captured by `&`, dangling after match.
  static inline const uint64_t test1 =
      apply_first(
          map_to_adders(mylist<uint64_t>::mycons(
              UINT64_C(10),
              mylist<uint64_t>::mycons(
                  UINT64_C(20), mylist<uint64_t>::mycons(
                                    UINT64_C(30), mylist<uint64_t>::mynil())))),
          5);
  /// test2: Sum of applying all adders to 0. (0+10) + (0+20) + (0+30) = 60.
  static inline const uint64_t test2 =
      sum_apply(
          map_to_adders(mylist<uint64_t>::mycons(
              UINT64_C(10),
              mylist<uint64_t>::mycons(
                  UINT64_C(20), mylist<uint64_t>::mycons(
                                    UINT64_C(30), mylist<uint64_t>::mynil())))),
          0);
  /// test3: Build adders, noise, then apply. (1+100) + (1+200) = 302.
  static inline const uint64_t test3 = []() {
    mylist<crane::fn<uint64_t(uint64_t)>> fns =
        map_to_adders(mylist<uint64_t>::mycons(
            UINT64_C(100),
            mylist<uint64_t>::mycons(UINT64_C(200),
                                     mylist<uint64_t>::mynil())));
    return sum_apply(fns, 1);
  }();
};
