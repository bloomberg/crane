#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct InnerFixCapturesFn {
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

  template <typename P, typename F>
  static P lst_rect(P nil0, F &&cons0, const lst &l) {
    // _stack holds the calls still to run and the work left after each.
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
        const lst &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<lst::Nil>(l.v())) {
          _result = nil0;
        } else {
          const auto &[n, l0] = std::get<lst::Cons>(l.v());
          _stack.emplace_back(_after_lst_rect{n, l0});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [n, l0] = std::move(std::get<_after_lst_rect>(_popped));
        _stack.pop_back();
        _result = cons0(n, *l0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F>
  static P lst_rec(P nil0, F &&cons0, const lst &l) {
    return lst_rect<P>(std::move(nil0), cons0, l);
  }

  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, const uint64_t &> &&
             std::is_invocable_r_v<uint64_t, F &, uint64_t &>
  static uint64_t walk(F &&f, const lst &l) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const lst *l;
    };

    struct _after_walk {
      uint64_t x;
      std::shared_ptr<lst> r;
    };

    using _frame = std::variant<_call, _after_walk>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const lst &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<lst::Nil>(l.v())) {
          _result = 0;
        } else {
          const auto &[x, r] = std::get<lst::Cons>(l.v());
          _stack.emplace_back(_after_walk{x, r});
          _stack.emplace_back(_call{r.get()});
        }
      } else {
        auto [x, r] = std::move(std::get<_after_walk>(_popped));
        _stack.pop_back();
        _result = [&]() {
          auto inner = [&](const lst &m, uint64_t a) -> uint64_t {
            const lst *cur_m = &m;
            while (const auto *c = std::get_if<lst::Cons>(&cur_m->v())) {
              const auto &[y, s] = *c;
              a = a + f(y);
              cur_m = s.get();
            }
            return a;
          };
          return inner(*r, f(x));
        }() + _result;
      }
    }
    return _result;
  }

  static lst mk(uint64_t n);
  static uint64_t go(uint64_t n);
};
