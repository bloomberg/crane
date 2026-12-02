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

struct DeepTailRecursionOverflow {
  /// A three-million-link value-type chain, built by a tail recursion and
  /// consumed by a non-tail one. Both recursions have to become loops, and the
  /// chain's destructor has to drain its own spine, or the C++ stack overflows
  /// on any one of the three.
  struct chain {
    // TYPES
    struct End_ {
      uint64_t a0;
    };

    struct Link {
      std::shared_ptr<chain> a0;
      uint64_t a1;
    };

    using variant_t = std::variant<End_, Link>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    chain() {}

    explicit chain(End_ _v) : v_(std::move(_v)) {}

    explicit chain(Link _v) : v_(std::move(_v)) {}

    static chain end_(uint64_t a0) { return chain(End_{a0}); }

    static chain link(crane::shared_child_slot<chain> a0, uint64_t a1) {
      return chain(Link{a0.take(), a1});
    }

    // MANIPULATORS
    ~chain() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<chain> {
        if (auto *_alt = std::get_if<Link>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a0);
          }
        }
        return nullptr;
      };
      std::shared_ptr<chain> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    chain(const chain &) = default;
    chain &operator=(const chain &) = default;
    chain(chain &&) = default;
    chain &operator=(chain &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
  static P chain_rect(F0 &&f, F1 &&f0, const chain &c) {
    // Explicit stack for the non-tail recursion of chain_rect.
    struct _call {
      const chain *c;
    };

    struct _after_chain_rect {
      std::shared_ptr<chain> c0;
      uint64_t n;
    };

    using _frame = std::variant<_call, _after_chain_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&c});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [c_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const chain &c = *c_ptr;
        if (std::holds_alternative<chain::End_>(c.v())) {
          const auto &[n] = std::get<chain::End_>(c.v());
          _result = f(n);
        } else {
          const auto &[c0, n] = std::get<chain::Link>(c.v());
          _stack.emplace_back(_after_chain_rect{c0, n});
          _stack.emplace_back(_call{c0.get()});
        }
      } else {
        auto [c0, n] = std::move(std::get<_after_chain_rect>(_popped));
        _stack.pop_back();
        _result = f0(*c0, std::move(_result), n);
      }
    }
    return _result;
  }

  template <typename P, typename F0, typename F1>
  static P chain_rec(F0 &&f, F1 &&f0, const chain &c) {
    return chain_rect<P>(f, f0, c);
  }

  static chain build(uint64_t n, chain acc);
  static uint64_t total_of(const chain &c);
  static inline const uint64_t deep =
      total_of(build(3000000, chain::end_(UINT64_C(0))));
};
