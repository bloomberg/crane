#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

/// A base case of a tail-modulo-cons loop inside an enum's match.
///
/// Tail modulo cons builds the result in a `while (true)` loop and leaves it
/// from a base case by `break`, once the base value is in place. A match on an
/// enum is a `switch`, where `break` leaves only the switch: the loop went
/// round again on the same input and never returned. `f Blue` reaches a base
/// case at once, inside the switch; `f Red` and `f Green` reach one through the
/// recursion, the second nested in a match inside the switch.
struct LoopifyTmcSwitchBase {
  struct num {
    // TYPES
    struct Z {};

    struct Su {
      std::shared_ptr<num> n;
    };

    using variant_t = std::variant<Z, Su>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    num() {}

    explicit num(Z _v) : v_(_v) {}

    explicit num(Su _v) : v_(std::move(_v)) {}

    static num z() { return num(Z{}); }

    static num su(crane::shared_child_slot<num> n) { return num(Su{n.take()}); }

    // MANIPULATORS
    ~num() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<num> {
        if (auto *_alt = std::get_if<Su>(&_v)) {
          if (_alt->n && _alt->n.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->n);
          }
        }
        return nullptr;
      };
      std::shared_ptr<num> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    num(const num &) = default;
    num &operator=(const num &) = default;
    num(num &&) = default;
    num &operator=(num &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
  static P num_rect(P z, F &&su, const num &n) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const num *n;
    };

    struct _after_num_rect {
      std::shared_ptr<num> n0;
    };

    using _frame = std::variant<_call, _after_num_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&n});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const num &n = *std::get<_call>(_popped).n;
        _stack.pop_back();
        if (std::holds_alternative<num::Z>(n.v())) {
          _result = z;
        } else {
          const auto &[n0] = std::get<num::Su>(n.v());
          _stack.emplace_back(_after_num_rect{n0});
          _stack.emplace_back(_call{n0.get()});
        }
      } else {
        auto [n0] = std::move(std::get<_after_num_rect>(_popped));
        _stack.pop_back();
        _result = su(*n0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F>
  static P num_rec(P z, F &&su, const num &n) {
    return num_rect<P>(std::move(z), su, n);
  }

  enum class Color { RED, GREEN, BLUE };

  template <typename P> static P color_rect(P red, P green, P blue, Color c) {
    switch (c) {
    case Color::RED: {
      return red;
    }
    case Color::GREEN: {
      return green;
    }
    case Color::BLUE: {
      return blue;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P color_rec(P red, P green, P blue, Color c) {
    return color_rect<P>(std::move(red), std::move(green), std::move(blue), c);
  }

  static num f(Color c, const num &n);
  static num of_nat(uint64_t n);
  static uint64_t to_nat(const num &n);
  static uint64_t run_f(Color c, uint64_t n);
};
