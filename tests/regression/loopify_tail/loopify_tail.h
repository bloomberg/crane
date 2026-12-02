#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <numeric>
#include <type_traits>
#include <utility>
#include <variant>

struct LoopifyTail {
  template <typename A> struct list {
    // TYPES
    struct Nil {};

    struct Cons {
      A a;
      std::shared_ptr<list<A>> l;
    };

    using variant_t = std::variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    list() {}

    explicit list(Nil _v) : v_(_v) {}

    explicit list(Cons _v) : v_(std::move(_v)) {}

    static list<A> nil() { return list<A>(Nil{}); }

    static list<A> cons(A a, crane::shared_child_slot<list<A>> l) {
      return list<A>(Cons{std::move(a), l.take()});
    }

    // MANIPULATORS
    ~list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<list<A>> {
        if (auto *_alt = std::get_if<Cons>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->l);
          }
        }
        return nullptr;
      };
      std::shared_ptr<list<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    list(const list &) = default;
    list &operator=(const list &) = default;
    list(list &&) = default;
    list &operator=(list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F1>
  static P list_rect(P f, F1 &&f0, const list<A> &l) {
    // Explicit stack for the non-tail recursion of list_rect.
    struct _call {
      const list<A> *l;
    };

    struct _after_list_rect {
      A y;
      std::shared_ptr<list<A>> l0;
    };

    using _frame = std::variant<_call, _after_list_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [l_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const list<A> &l = *l_ptr;
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          _result = f;
        } else {
          const auto &[y, l0] = std::get<typename list<A>::Cons>(l.v());
          _stack.emplace_back(_after_list_rect{y, l0});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [y, l0] = std::move(std::get<_after_list_rect>(_popped));
        _stack.pop_back();
        _result = f0(y, *l0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F1>
  static P list_rec(P f, F1 &&f0, const list<A> &l) {
    return list_rect<A, P>(std::move(f), f0, l);
  }

  /// Tail-recursive: last element of a list
  template <typename A> static A last(A x, const list<A> &l) {
    // Tail recursion as a loop.
    const list<A> *cur_l = &l;
    A cur_x = std::move(x);
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l->v())) {
        return cur_x;
      } else {
        const auto &[y, ls] = std::get<typename list<A>::Cons>(cur_l->v());
        cur_l = ls.get();
        cur_x = y;
      }
    }
  }

  /// Tail-recursive: length with accumulator
  template <typename A>
  static uint64_t length_acc(uint64_t acc, const list<A> &l) {
    // Tail recursion as a loop.
    const list<A> *cur_l = &l;
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l->v())) {
        return acc;
      } else {
        const auto &[_, ls] = std::get<typename list<A>::Cons>(cur_l->v());
        cur_l = ls.get();
        ++acc;
      }
    }
  }

  template <typename A> static uint64_t length(const list<A> &l) {
    return length_acc<A>(0, l);
  }

  /// Tail-recursive: membership test
  static bool member(uint64_t x, const list<uint64_t> &l);
  /// Tail-recursive: nth element
  static uint64_t nth(uint64_t n, const list<uint64_t> &l, uint64_t default_);

  /// Tail-recursive: fold_left
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename A, typename B, typename F0>
    requires std::is_invocable_r_v<B, F0 &, B &&, const A &>
  static B fold_left(F0 &&f, B acc, const list<A> &l) {
    // Tail recursion as a loop.
    const list<A> *cur_l = &l;
    B cur_acc = std::move(acc);
    while (true) {
      if (std::holds_alternative<typename list<A>::Nil>(cur_l->v())) {
        return cur_acc;
      } else {
        const auto &[x, xs] = std::get<typename list<A>::Cons>(cur_l->v());
        cur_l = xs.get();
        cur_acc = f(std::move(cur_acc), x);
      }
    }
  }

  /// Tail-recursive: lookup in association list
  static uint64_t lookup(uint64_t key,
                         const list<std::pair<uint64_t, uint64_t>> &l);
};
