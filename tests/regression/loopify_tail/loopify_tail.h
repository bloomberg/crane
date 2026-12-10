#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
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

  template <typename A, typename P, typename F>
  static P list_rect(P nil0, F &&cons0, const list<A> &l) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const list<A> *l;
    };

    struct _after_list_rect {
      A a;
      std::shared_ptr<list<A>> l0;
    };

    using _frame = std::variant<_call, _after_list_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const list<A> &l = *std::get<_call>(_popped).l;
        _stack.pop_back();
        if (std::holds_alternative<typename list<A>::Nil>(l.v())) {
          _result = nil0;
        } else {
          const auto &[a, l0] = std::get<typename list<A>::Cons>(l.v());
          _stack.emplace_back(_after_list_rect{a, l0});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [a, l0] = std::move(std::get<_after_list_rect>(_popped));
        _stack.pop_back();
        _result = cons0(a, *l0, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F>
  static P list_rec(P nil0, F &&cons0, const list<A> &l) {
    return list_rect<A, P>(std::move(nil0), cons0, l);
  }

  /// Tail-recursive: last element of a list.
  template <typename A> static A last(A x, const list<A> &l) {
    const list<A> *cur_l = &l;
    A cur_x = std::move(x);
    while (const auto *c = std::get_if<typename list<A>::Cons>(&cur_l->v())) {
      const auto &[y, ls] = *c;
      cur_l = ls.get();
      cur_x = y;
    }
    return cur_x;
  }

  /// Tail-recursive: length with accumulator.
  template <typename A>
  static uint64_t length_acc(uint64_t acc, const list<A> &l) {
    const list<A> *cur_l = &l;
    while (const auto *c = std::get_if<typename list<A>::Cons>(&cur_l->v())) {
      const auto &[_, ls] = *c;
      cur_l = ls.get();
      ++acc;
    }
    return acc;
  }

  template <typename A> static uint64_t length(const list<A> &l) {
    return length_acc<A>(0, l);
  }

  /// Tail-recursive: membership test.
  static bool member(uint64_t x, const list<uint64_t> &l);
  /// Tail-recursive: nth element.
  static uint64_t nth(uint64_t n, const list<uint64_t> &l, uint64_t default_);

  /// Tail-recursive: fold_left.
  template <typename A, typename B, typename F>
    requires std::is_invocable_r_v<B, F &, B &&, const A &>
  static B fold_left(F &&f, B acc, const list<A> &l) {
    const list<A> *cur_l = &l;
    B cur_acc = std::move(acc);
    while (const auto *c = std::get_if<typename list<A>::Cons>(&cur_l->v())) {
      const auto &[x, xs] = *c;
      cur_l = xs.get();
      cur_acc = f(std::move(cur_acc), x);
    }
    return cur_acc;
  }

  /// Tail-recursive: lookup in association list.
  static uint64_t lookup(uint64_t key,
                         const list<std::pair<uint64_t, uint64_t>> &l);
};
