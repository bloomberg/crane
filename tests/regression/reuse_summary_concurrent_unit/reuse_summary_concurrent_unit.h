#pragma once
/// @file
/// `Set Crane Reuse` with `Set Crane NonAtomicRc` in a unit that spawns
/// threads.  The request is withheld from such a unit, so no cell is
/// recycled here; but which parameters a function owns is settled once for
/// the whole program, before any unit decides whether it is concurrent.
///
/// `churn` matches on `n`, and its `O` arm rebuilds `O`: a reuse candidate.
/// Whether that makes `n` owned must not depend on the unit's concurrency,
/// or the parameters settled for the program and the ones its body reads at
/// generation disagree (a `CRANE_CHECK_IR` violation).  Both read the
/// program-wide request.

#include "crane_fn.h"
#include "shared_block.h"
#include <atomic>
#include <cstdint>
#include <future>
#include <iostream>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

struct ReuseSummaryConcurrentUnit {
  struct lst {
    // TYPES
    struct Nil {};

    struct Cons {
      uint64_t a0;
      std::shared_ptr<lst> a1;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    lst() {}

    explicit lst(Nil _v) : v_(_v) {}

    explicit lst(Cons _v) : v_(std::move(_v)) {}

    static lst nil() { return lst(Nil{}); }

    static lst cons(uint64_t a0, crane::shared_child_slot<lst> a1) {
      return lst(Cons{a0, a1.take()});
    }

    // MANIPULATORS
    ~lst() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<lst> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<lst> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    lst(const lst &) = default;
    lst &operator=(const lst &) = default;
    lst(lst &&) = default;
    lst &operator=(lst &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename F1>
  static T1 lst_rect(T1 f, F1 &&f0, const lst &l) {
    if (std::holds_alternative<typename lst::Nil>(l.v())) {
      return f;
    } else {
      const auto &[a0, a1] = std::get<typename lst::Cons>(l.v());
      return f0(a0, *a1, lst_rect<T1>(std::move(f), f0, *a1));
    }
  }

  template <typename T1, typename F1>
  static T1 lst_rec(T1 f, F1 &&f0, const lst &l) {
    return lst_rect<T1>(std::move(f), f0, l);
  }

  static lst build(uint64_t n);
  static uint64_t len(const lst &l);
  [[gnu::used]] static inline const lst shared = build(UINT64_C(4));
  static uint64_t step(const lst &l);
  static uint64_t churn(uint64_t n, const lst &l);
  static inline const uint64_t total = churn(UINT64_C(3), shared);
  static void worker(uint64_t n);
  static void test();
  static void run();
};
