#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
#include <cstdint>
#include <memory>
#include <numeric>
#include <type_traits>
#include <utility>
#include <variant>

struct LoopifyMultiRecursion {
  static uint64_t mixed_arith_fuel(uint64_t fuel, uint64_t n);
  static uint64_t mixed_arith(uint64_t n);
  static bool bool_or_chain_fuel(uint64_t fuel, uint64_t n, uint64_t target);
  static uint64_t bool_or_chain(uint64_t n, uint64_t target);
  static bool bool_and_chain_fuel(uint64_t fuel, uint64_t n);
  static uint64_t bool_and_chain(uint64_t n);

  struct quadtree {
    // TYPES
    struct QLeaf {
      uint64_t a0;
    };

    struct QQuad {
      std::shared_ptr<quadtree> a0;
      std::shared_ptr<quadtree> a1;
      std::shared_ptr<quadtree> a2;
      std::shared_ptr<quadtree> a3;
    };

    using variant_t = std::variant<QLeaf, QQuad>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    quadtree() {}

    explicit quadtree(QLeaf _v) : v_(std::move(_v)) {}

    explicit quadtree(QQuad _v) : v_(std::move(_v)) {}

    static quadtree qleaf(uint64_t a0) { return quadtree(QLeaf{a0}); }

    static quadtree qquad(crane::shared_child_slot<quadtree> a0,
                          crane::shared_child_slot<quadtree> a1,
                          crane::shared_child_slot<quadtree> a2,
                          crane::shared_child_slot<quadtree> a3) {
      return quadtree(QQuad{a0.take(), a1.take(), a2.take(), a3.take()});
    }

    // MANIPULATORS
    ~quadtree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<QLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<QQuad>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1) ||
              (_alt->a3 && _alt->a3.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<quadtree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<QQuad>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
          }
          if (_alt->a3 && _alt->a3.use_count() == 1) {
            _stack.push_back(std::move(_alt->a3));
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

    quadtree(const quadtree &) = default;
    quadtree &operator=(const quadtree &) = default;
    quadtree(quadtree &&) = default;
    quadtree &operator=(quadtree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
  static P quadtree_rect(F0 &&f, F1 &&f0, const quadtree &q) {
    // Explicit stack for the non-tail recursion of quadtree_rect.
    struct _call {
      const quadtree *q;
    };

    struct _after_first_quadtree_rect {
      std::shared_ptr<quadtree> q0;
      const quadtree *q1;
      const quadtree *q2;
      const quadtree *q3;
    };

    struct _after_second_quadtree_rect {
      std::shared_ptr<quadtree> q0;
      const quadtree *q1;
      const quadtree *q2;
      const quadtree *q3;
      P quadtree_rect_result;
    };

    struct _after_third_quadtree_rect {
      std::shared_ptr<quadtree> q0;
      const quadtree *q1;
      const quadtree *q2;
      const quadtree *q3;
      P quadtree_rect_result_0;
      P quadtree_rect_result_1;
    };

    struct _after_fourth_quadtree_rect {
      std::shared_ptr<quadtree> q0;
      const quadtree *q1;
      const quadtree *q2;
      const quadtree *q3;
      P quadtree_rect_result_0;
      P quadtree_rect_result_1;
      P quadtree_rect_result_2;
    };

    using _frame = std::variant<
        _call, _after_first_quadtree_rect, _after_second_quadtree_rect,
        _after_third_quadtree_rect, _after_fourth_quadtree_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&q});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [q_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const quadtree &q = *q_ptr;
        if (std::holds_alternative<quadtree::QLeaf>(q.v())) {
          const auto &[n] = std::get<quadtree::QLeaf>(q.v());
          _result = f(n);
        } else {
          const auto &[q0, q1, q2, q3] = std::get<quadtree::QQuad>(q.v());
          _stack.emplace_back(
              _after_first_quadtree_rect{q0, q1.get(), q2.get(), q3.get()});
          _stack.emplace_back(_call{q0.get()});
        }
      } else if (std::holds_alternative<_after_first_quadtree_rect>(_popped)) {
        auto [q0, q1_ptr, q2_ptr, q3_ptr] =
            std::move(std::get<_after_first_quadtree_rect>(_popped));
        _stack.pop_back();
        const quadtree &q1 = *q1_ptr;
        const quadtree &q2 = *q2_ptr;
        const quadtree &q3 = *q3_ptr;
        _stack.emplace_back(
            _after_second_quadtree_rect{std::move(q0), &q1, &q2, &q3,
                                        std::move(_result)});
        _stack.emplace_back(_call{&q1});
      } else if (std::holds_alternative<_after_second_quadtree_rect>(_popped)) {
        auto [q0, q1_ptr, q2_ptr, q3_ptr, quadtree_rect_result] =
            std::move(std::get<_after_second_quadtree_rect>(_popped));
        _stack.pop_back();
        const quadtree &q1 = *q1_ptr;
        const quadtree &q2 = *q2_ptr;
        const quadtree &q3 = *q3_ptr;
        _stack.emplace_back(_after_third_quadtree_rect{
            std::move(q0), &q1, &q2, &q3, std::move(quadtree_rect_result),
            std::move(_result)});
        _stack.emplace_back(_call{&q2});
      } else if (std::holds_alternative<_after_third_quadtree_rect>(_popped)) {
        auto [q0, q1_ptr, q2_ptr, q3_ptr, quadtree_rect_result_0,
              quadtree_rect_result_1] =
            std::move(std::get<_after_third_quadtree_rect>(_popped));
        _stack.pop_back();
        const quadtree &q1 = *q1_ptr;
        const quadtree &q2 = *q2_ptr;
        const quadtree &q3 = *q3_ptr;
        _stack.emplace_back(_after_fourth_quadtree_rect{
            std::move(q0), &q1, &q2, &q3, std::move(quadtree_rect_result_0),
            std::move(quadtree_rect_result_1), std::move(_result)});
        _stack.emplace_back(_call{&q3});
      } else {
        auto [q0, q1_ptr, q2_ptr, q3_ptr, quadtree_rect_result_0,
              quadtree_rect_result_1, quadtree_rect_result_2] =
            std::move(std::get<_after_fourth_quadtree_rect>(_popped));
        _stack.pop_back();
        const quadtree &q1 = *q1_ptr;
        const quadtree &q2 = *q2_ptr;
        const quadtree &q3 = *q3_ptr;
        _result = f0(*q0, std::move(quadtree_rect_result_0), q1,
                     std::move(quadtree_rect_result_1), q2,
                     std::move(quadtree_rect_result_2), q3, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F0, typename F1>
  static P quadtree_rec(F0 &&f, F1 &&f0, const quadtree &q) {
    return quadtree_rect<P>(f, f0, q);
  }

  static uint64_t quad_count_leaves(const quadtree &t);
  static uint64_t quad_depth(const quadtree &t);
  static uint64_t hofstadter_q_fuel(uint64_t fuel, uint64_t n);
  static uint64_t hofstadter_q(uint64_t n);
};
