#pragma once
/// @file
/// Perceus reuse for a constructor whose pattern names one field and leaves the
/// other anonymous. The reuse arm decided which fields to bind out of the
/// recycled node by reading the pattern's binders last field first against the
/// fields first field first, so `Cons x _` bound the anonymous tail and not
/// `x`, which the body then named undeclared, and `Cons _ xs` bound nothing it
/// could recycle and declined reuse.

#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <utility>
#include <variant>
#define CRANE_NON_ATOMIC_RC 1
#include "rc.h"

struct ReuseArmFieldOrder {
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

    static lst of(std::initializer_list<uint64_t> xs) {
      lst l = lst::nil();
      for (auto &x : std::views::reverse(xs)) {
        l = lst::cons(x, std::move(l));
      }
      return l;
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

  template <typename P, typename F>
  static P lst_rect(P nil, F &&cons, const lst &l) {
    if (std::holds_alternative<lst::Nil>(l.v())) {
      return nil;
    }
    const auto &[n, l0] = std::get<lst::Cons>(l.v());
    return cons(n, *l0, lst_rect<P>(std::move(nil), cons, *l0));
  }

  template <typename P, typename F>
  static P lst_rec(P nil, F &&cons, const lst &l) {
    return lst_rect<P>(std::move(nil), cons, l);
  }

  static lst zero_heads(lst l);
  static lst keep_head(lst l);
  static uint64_t sum(const lst &l);
  static uint64_t len(const lst &l);
  static inline const lst l3 = lst::of({5, 6, 7});
  static inline const uint64_t zeroed_len = len(zero_heads(l3));
  static inline const uint64_t zeroed_sum = sum(zero_heads(l3));
  static inline const uint64_t kept_sum = sum(keep_head(l3));
  static inline const uint64_t kept_len = len(keep_head(l3));
};
