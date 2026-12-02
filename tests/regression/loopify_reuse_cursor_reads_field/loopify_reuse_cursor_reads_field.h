#pragma once
/// @file
/// A tail-modulo-cons loop with the Perceus reuse cursor, where the iteration
/// reads the recursive field it walks to besides walking to it.
///
/// `crane::reuse_step` moves that field out of a uniquely owned cell, ahead of
/// the cell being recycled into the output. The new cell's argument
/// `x + len xs` in `pairs`, and the next accumulator `len xs` in `weigh`, were
/// evaluated after the step, through the null handle it had left.

#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>
#define CRANE_NON_ATOMIC_RC 1
#include "rc.h"
#include "small_vector.h"

struct LoopifyReuseCursorReadsField {
  struct lst {
    // TYPES
    struct Nil {};

    struct Cons {
      uint64_t a0;
      crane::rc<lst> a1;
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

    static lst cons(uint64_t a0, crane::child_slot<lst> a1) {
      return lst(Cons{a0, a1.take()});
    }

    static lst cons_crane_reuse(crane::rc<lst> _tok, uint64_t a0, lst a1) {
      return lst(
          Cons{a0,
               crane::make_rc_reusing<lst>(std::move(_tok), std::move(a1))});
    }

    // MANIPULATORS
    ~lst() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> crane::rc<lst> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      crane::rc<lst> _cur = _next(v_mut());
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
    // Explicit stack for the non-tail recursion of lst_rect.
    struct _call {
      const lst *l;
    };

    struct _after_lst_rect {
      uint64_t n;
      crane::rc<lst> l0;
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
        } else {
          const auto &[n, l0] = std::get<lst::Cons>(l.v());
          _stack.emplace_back(_after_lst_rect{n, l0});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [n, l0] = std::move(std::get<_after_lst_rect>(_popped));
        _stack.pop_back();
        _result = f0(n, *l0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F1>
  static P lst_rec(P f, F1 &&f0, const lst &l) {
    return lst_rect<P>(std::move(f), f0, l);
  }

  static uint64_t len(const lst &l);
  static uint64_t sum(const lst &l);
  static lst pairs(lst l);
  static lst weigh(uint64_t acc, lst l);
};
