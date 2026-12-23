#pragma once
/// @file
/// Crane bug: compile error, "use of undeclared identifier 'T1'". Under
/// `Loopify` with `Mapping.DequeList`, `f` rebuilds a cell of the parametric
/// type `d` front to back, and the cell's empty `list (d A)` field is built at
/// `d`'s own type variable, which has another name in `f`:
/// std::make_shared\<std::decay_t\<decltype(std::deque\<d\<T1\>\>{})\>\>(
/// std::deque\<d\<A\>\>{}) With `list A` in place of `list (d A)`, with a `d`
/// that is not parametric, with the old list put back, or without `DequeList`,
/// it compiles. Found by cranefuzz round 55 (FZ_ADT). Expected: compiles;
/// `t = 1`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <deque>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct LoopifyDequeListFieldTypeVar {
  template <typename A> struct d {
    // TYPES
    struct E {};

    struct K {
      std::shared_ptr<std::deque<d<A>>> a0;
      std::shared_ptr<d<A>> a1;
    };

    using variant_t = std::variant<E, K>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    d() {}

    explicit d(E _v) : v_(_v) {}

    explicit d(K _v) : v_(std::move(_v)) {}

    static d<A> e() { return d<A>(E{}); }

    static d<A> k(std::deque<d<A>> a0, crane::shared_child_slot<d<A>> a1) {
      return d<A>(
          K{std::make_shared<std::deque<d<A>>>(std::move(a0)), a1.take()});
    }

    // MANIPULATORS
    ~d() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<E>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<d<A>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<K>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            for (auto &_elem : *_alt->a0) {
              _stack.push_back(std::make_shared<d<A>>(std::move(_elem)));
            }
            _alt->a0.reset();
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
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
  };

  template <typename A, typename P, typename F>
  static P d_rect(P e, F &&k, const d<A> &d0) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const d<A> *d0;
    };

    struct _after_d_rect {
      std::shared_ptr<std::deque<d<A>>> l;
      std::shared_ptr<d<A>> d1;
    };

    using _frame = std::variant<_call, _after_d_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&d0});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const d<A> &d0 = *std::get<_call>(_popped).d0;
        _stack.pop_back();
        if (std::holds_alternative<typename d<A>::E>(d0.v())) {
          _result = e;
        } else {
          const auto &[l, d1] = std::get<typename d<A>::K>(d0.v());
          _stack.emplace_back(_after_d_rect{l, d1});
          _stack.emplace_back(_call{d1.get()});
        }
      } else {
        auto [l, d1] = std::move(std::get<_after_d_rect>(_popped));
        _stack.pop_back();
        _result = k(*l, *d1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F>
  static P d_rec(P e, F &&k, const d<A> &d0) {
    return d_rect<A, P>(std::move(e), k, d0);
  }

  template <typename A> static d<A> f(const d<A> &t0) {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<d<A>> _root{};
    std::shared_ptr<d<A>> *_write = nullptr;
    const d<A> *cur_t0 = &t0;
    while (const auto *k = std::get_if<typename d<A>::K>(&cur_t0->v())) {
      const auto &[_, a] = *k;
      auto _cell = typename d<A>::K(
          std::make_shared<std::deque<d<A>>>(std::deque<d<A>>{}), nullptr);
      d<A> &_node =
          _write ? *(*_write = std::make_shared<d<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename d<A>::K>(_node.v_mut()).a1;
      cur_t0 = a.get();
    }
    auto _value = d<A>::e();
    (_write ? *(*_write = std::make_shared<d<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  static inline const uint64_t t =
      (std::holds_alternative<d<uint64_t>::E>(
           d<uint64_t>::k(std::deque<d<uint64_t>>{},
                          d<uint64_t>::e())
               .v()) ? UINT64_C(2) : UINT64_C(1));
};
