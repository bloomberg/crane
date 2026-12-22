#pragma once
/// @file
/// Under `Loopify`, two calls on the halves of a pair field, bound by a `let`,
/// then two on other fields. A frame saved for a later call takes by move what
/// an earlier one restored. Next to `loopify_conditional_call_frame_save`.
/// Expected: extracts under `CRANE_CHECK_IR`; `t = 4`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct LoopifyPairFieldFrameSave {
  struct p {
    // TYPES
    struct L {};

    struct N {
      std::shared_ptr<std::pair<p, p>> a0;
      std::shared_ptr<p> a1;
      std::shared_ptr<p> a2;
    };

    using variant_t = std::variant<L, N>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    p() {}

    explicit p(L _v) : v_(_v) {}

    explicit p(N _v) : v_(std::move(_v)) {}

    static p l() { return p(L{}); }

    static p n(std::pair<p, p> a0, crane::shared_child_slot<p> a1,
               crane::shared_child_slot<p> a2) {
      return p(N{std::make_shared<std::pair<p, p>>(std::move(a0)), a1.take(),
                 a2.take()});
    }

    // MANIPULATORS
    ~p() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<L>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<p>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<N>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _stack.push_back(std::make_shared<p>(std::move(_alt->a0->first)));
            _stack.push_back(std::make_shared<p>(std::move(_alt->a0->second)));
            _alt->a0.reset();
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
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

    p(const p &) = default;
    p &operator=(const p &) = default;
    p(p &&) = default;
    p &operator=(p &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F> static P p_rect(P l, F &&n, const p &p0) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const p *p0;
    };

    struct _after_first_p_rect {
      std::shared_ptr<std::pair<p, p>> p1;
      std::shared_ptr<p> p2;
      const p *p3;
    };

    struct _after_second_p_rect {
      std::shared_ptr<std::pair<p, p>> p1;
      std::shared_ptr<p> p2;
      const p *p3;
      P p_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_p_rect, _after_second_p_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&p0});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const p &p0 = *std::get<_call>(_popped).p0;
        _stack.pop_back();
        if (std::holds_alternative<p::L>(p0.v())) {
          _result = l;
        } else {
          const auto &[p1, p2, p3] = std::get<p::N>(p0.v());
          _stack.emplace_back(_after_first_p_rect{p1, p2, p3.get()});
          _stack.emplace_back(_call{p2.get()});
        }
      } else if (std::holds_alternative<_after_first_p_rect>(_popped)) {
        const p &p3 = *std::get<_after_first_p_rect>(_popped).p3;
        auto [p1, p2, _] = std::move(std::get<_after_first_p_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_second_p_rect{std::move(p1), std::move(p2),
                                                 &p3, std::move(_result)});
        _stack.emplace_back(_call{&p3});
      } else {
        const p &p3 = *std::get<_after_second_p_rect>(_popped).p3;
        auto [p1, p2, _, p_rect_result] =
            std::move(std::get<_after_second_p_rect>(_popped));
        _stack.pop_back();
        _result = n(*p1, *p2, std::move(p_rect_result), p3, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F> static P p_rec(P l, F &&n, const p &p0) {
    return p_rect<P>(std::move(l), n, p0);
  }

  static uint64_t size(const p &t0);
  static inline const uint64_t t =
      size(p::n(std::make_pair(p::l(), p::l()), p::l(), p::l()));
};
