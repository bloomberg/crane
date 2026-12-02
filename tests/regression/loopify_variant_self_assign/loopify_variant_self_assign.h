#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

/// KNOWN BUG: self-assignment of a loop variable from its own sub-field.
///
/// `drain` is tail recursive. One branch passes a freshly built list, so the
/// loop variable for `l` has to be an owning value rather than a pointer; the
/// other branch passes the scrutinee's own tail, which loopification emits as a
/// direct self-assignment:
///
/// const auto \&`a0, a1` = std::get\<Cons\>(_loop_l.v()); _loop_s = _loop_s +
/// a0; _loop_l = *a1; // source is owned by _loop_l itself
///
/// `_loop_l` is the sole owner of the cell `a1` points at, so the assignment
/// destroys its own source. When the source cell uses a *different* constructor
/// than the destination (`One` vs `Cons`), std::variant's assignment path is
/// destroy-then-construct: it runs `~Cons`, which drops the last shared_ptr to
/// the `One` cell, and then copy-constructs `One` out of the freed cell.
///
/// A three-constructor inductive is what makes this visible: with only two
/// constructors the surviving alternative is the empty `Nil`, so nothing is
/// read back out of the freed storage.
///
/// Expected: `go 8 = 20`, `go 12 = 42` (checked with `Compute` in Rocq).
/// Actual: both return 2, plus an ASan heap-use-after-free.
///
/// Without `Set Crane Loopify` the same file extracts to correct code.
struct LoopifyVariantSelfAssign {
  struct lst {
    // TYPES
    struct Nil {};

    struct One {
      uint64_t a0;
    };

    struct Cons {
      uint64_t a0;
      std::shared_ptr<lst> a1;
    };

    using variant_t = std::variant<Nil, One, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    lst() {}

    explicit lst(Nil _v) : v_(_v) {}

    explicit lst(One _v) : v_(std::move(_v)) {}

    explicit lst(Cons _v) : v_(std::move(_v)) {}

    static lst nil() { return lst(Nil{}); }

    static lst one(uint64_t a0) { return lst(One{a0}); }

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

  template <typename P, typename F1, typename F2>
    requires std::is_invocable_r_v<P, F1 &, const uint64_t &>
  static P lst_rect(P f, F1 &&f0, F2 &&f1, const lst &l) {
    // Explicit stack for the non-tail recursion of lst_rect.
    struct _call {
      const lst *l;
    };

    struct _after_lst_rect {
      uint64_t n;
      std::shared_ptr<lst> l0;
    };

    using _frame = std::variant<_call, _after_lst_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const lst &l = *l_ptr;
        if (std::holds_alternative<lst::Nil>(l.v())) {
          _result = f;
        } else if (std::holds_alternative<lst::One>(l.v())) {
          const auto &[n] = std::get<lst::One>(l.v());
          _result = f0(n);
        } else {
          const auto &[n, l0] = std::get<lst::Cons>(l.v());
          _stack.emplace_back(_after_lst_rect{n, l0});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [n, l0] = std::move(std::get<_after_lst_rect>(_popped));
        _stack.pop_back();
        _result = f1(n, *l0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F1, typename F2>
  static P lst_rec(P f, F1 &&f0, F2 &&f1, const lst &l) {
    return lst_rect<P>(std::move(f), f0, f1, l);
  }

  static uint64_t drain(uint64_t n, const lst &l, uint64_t s);
  static uint64_t go(uint64_t n);
};
