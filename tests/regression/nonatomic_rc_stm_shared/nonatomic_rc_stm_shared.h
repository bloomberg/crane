#pragma once
/// @file
/// `Set Crane NonAtomicRc` is a promise that the program's values are used from
/// one thread at a time. A unit using `Monads.STM` breaks it even though it
/// starts no thread itself: transactional memory exists to be shared by the
/// threads its caller starts. The driver pushes onto one TVar-held list from
/// several `std::thread`s, so every `read_tvar` copies a count another thread
/// is updating -- with a non-atomic count, cells are freed while still
/// reachable.
///
/// Crane withholds the request from such a unit (it keeps `std::shared_ptr` and
/// warns `crane-non-atomic-rc-concurrent`), and the header checks
/// `crane::rc_is_atomic` after its includes.

#include "crane_fn.h"
#include "shared_block.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stm_adapter.h>
#include <utility>
#include <variant>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

struct NonatomicRcSTMShared {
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

  template <typename P, typename F1>
  static P lst_rect(P f, F1 &&f0, const lst &l) {
    if (std::holds_alternative<lst::Nil>(l.v())) {
      return f;
    } else {
      const auto &[n, l0] = std::get<lst::Cons>(l.v());
      return f0(n, *l0, lst_rect<P>(std::move(f), f0, *l0));
    }
  }

  template <typename P, typename F1>
  static P lst_rec(P f, F1 &&f0, const lst &l) {
    return lst_rect<P>(std::move(f), f0, l);
  }

  static uint64_t len(const lst &l);
  static stm::TVar<lst> make();
  static void push(const stm::TVar<lst> &t, uint64_t n);
  static uint64_t size(const stm::TVar<lst> &t);
};
