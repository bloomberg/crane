#pragma once
/// @file
/// With lists mapped to `std::deque`, the pattern `_ :: y :: _` copies the tail
/// into a deque of the turn's own, and `y` lies in that copy. A member function
/// recursing on `y` is no loop over `const d *cur`, which would point into the
/// copy past the end of its scope: it calls itself. The type `e` comes first so
/// that `f` is a member function of `d`. Expected: `t = 42`.

#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <deque>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct DequeMethodRecursionDanglingTail {
  struct e {
    // TYPES
    struct E0 {};

    struct F {
      uint64_t a0;
    };

    using variant_t = std::variant<E0, F>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(E0 _v) : v_(_v) {}

    explicit e(F _v) : v_(std::move(_v)) {}

    static e e0() { return e(E0{}); }

    static e f(uint64_t a0) { return e(F{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename G> P e_rec(P e0, G &&f0) const {
      return this->template e_rect<P>(std::move(e0), f0);
    }

    template <typename P, typename G>
      requires std::is_invocable_r_v<P, G &, const uint64_t &>
    P e_rect(P e0, G &&f0) const {
      if (std::holds_alternative<E0>(this->v())) {
        return e0;
      }
      const auto &[n] = std::get<F>(this->v());
      return f0(n);
    }
  };

  struct d {
    // TYPES
    struct K {
      std::shared_ptr<std::deque<d>> a0;
      uint64_t a1;
    };

    using variant_t = std::variant<K>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(K _v) : v_(std::move(_v)) {}

    static d k(std::deque<d> a0, uint64_t a1) {
      return d(K{std::make_shared<std::deque<d>>(std::move(a0)), a1});
    }

    // MANIPULATORS
    ~d() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<std::shared_ptr<d>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<K>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            for (auto &_elem : *_alt->a0) {
              _stack.push_back(std::make_shared<d>(std::move(_elem)));
            }
            _alt->a0.reset();
          }
        }
      };
      _drain(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (_cur.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          _drain(_cur->v_mut());
        }
      }
    }

    d(const d &) = default;
    d &operator=(const d &) = default;
    d(d &&) = default;
    d &operator=(d &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t f(uint64_t a) const {
      const auto &[l, n] = std::get<K>(this->v());
      if ((*l).empty()) {
        return a * 5 + n;
      } else {
        const d &_x = (*l).front();
        std::deque<d> l0 = std::deque<d>((*l).begin() + 1, (*l).end());
        if (l0.empty()) {
          return a * 5 + n;
        } else {
          const d &y = l0.front();
          std::deque<d> _x0 = std::deque<d>(l0.begin() + 1, l0.end());
          return y.f(a + n);
        }
      }
    }

    template <typename P, typename F> P d_rec(F &&k) const {
      return this->template d_rect<P>(k);
    }

    template <typename P, typename F> P d_rect(F &&k) const {
      const auto &[l, n] = std::get<K>(this->v());
      return k(*l, n);
    }
  };

  static inline const uint64_t t = d::k(
      [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(d::k(std::deque<d>{}, 5), [](auto _a0, auto _a1) {
        _a1.push_front(_a0);
        return _a1;
      }(d::k(std::deque<d>{}, 7), std::deque<d>{})),
      4).f(3);
};
