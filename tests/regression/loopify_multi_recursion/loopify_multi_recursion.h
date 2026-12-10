#pragma once
/// @file

#include "crane_fn.h"
#include "saturating.h"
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

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P quadtree_rect(F &&qLeaf, G &&qQuad, const quadtree &q) {
    // _stack holds the calls still to run and the work left after each.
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
        const quadtree &q = *std::get<_call>(_popped).q;
        _stack.pop_back();
        if (std::holds_alternative<quadtree::QLeaf>(q.v())) {
          const auto &[n] = std::get<quadtree::QLeaf>(q.v());
          _result = qLeaf(n);
        } else {
          const auto &[q0, q1, q2, q3] = std::get<quadtree::QQuad>(q.v());
          _stack.emplace_back(
              _after_first_quadtree_rect{q0, q1.get(), q2.get(), q3.get()});
          _stack.emplace_back(_call{q0.get()});
        }
      } else if (std::holds_alternative<_after_first_quadtree_rect>(_popped)) {
        const quadtree &q1 = *std::get<_after_first_quadtree_rect>(_popped).q1;
        const quadtree &q2 = *std::get<_after_first_quadtree_rect>(_popped).q2;
        const quadtree &q3 = *std::get<_after_first_quadtree_rect>(_popped).q3;
        auto [q0, _, _, _] =
            std::move(std::get<_after_first_quadtree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_quadtree_rect{std::move(q0), &q1, &q2, &q3,
                                        std::move(_result)});
        _stack.emplace_back(_call{&q1});
      } else if (std::holds_alternative<_after_second_quadtree_rect>(_popped)) {
        const quadtree &q1 = *std::get<_after_second_quadtree_rect>(_popped).q1;
        const quadtree &q2 = *std::get<_after_second_quadtree_rect>(_popped).q2;
        const quadtree &q3 = *std::get<_after_second_quadtree_rect>(_popped).q3;
        auto [q0, _, _, _, quadtree_rect_result] =
            std::move(std::get<_after_second_quadtree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_third_quadtree_rect{
            std::move(q0), &q1, &q2, &q3, std::move(quadtree_rect_result),
            std::move(_result)});
        _stack.emplace_back(_call{&q2});
      } else if (std::holds_alternative<_after_third_quadtree_rect>(_popped)) {
        const quadtree &q1 = *std::get<_after_third_quadtree_rect>(_popped).q1;
        const quadtree &q2 = *std::get<_after_third_quadtree_rect>(_popped).q2;
        const quadtree &q3 = *std::get<_after_third_quadtree_rect>(_popped).q3;
        auto [q0, _, _, _, quadtree_rect_result_0, quadtree_rect_result_1] =
            std::move(std::get<_after_third_quadtree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_fourth_quadtree_rect{
            std::move(q0), &q1, &q2, &q3, std::move(quadtree_rect_result_0),
            std::move(quadtree_rect_result_1), std::move(_result)});
        _stack.emplace_back(_call{&q3});
      } else {
        const quadtree &q1 = *std::get<_after_fourth_quadtree_rect>(_popped).q1;
        const quadtree &q2 = *std::get<_after_fourth_quadtree_rect>(_popped).q2;
        const quadtree &q3 = *std::get<_after_fourth_quadtree_rect>(_popped).q3;
        auto [q0, _, _, _, quadtree_rect_result_0, quadtree_rect_result_1,
              quadtree_rect_result_2] =
            std::move(std::get<_after_fourth_quadtree_rect>(_popped));
        _stack.pop_back();
        _result =
            qQuad(*q0, std::move(quadtree_rect_result_0), q1,
                  std::move(quadtree_rect_result_1), q2,
                  std::move(quadtree_rect_result_2), q3, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G>
  static P quadtree_rec(F &&qLeaf, G &&qQuad, const quadtree &q) {
    return quadtree_rect<P>(qLeaf, qQuad, q);
  }

  static uint64_t quad_count_leaves(const quadtree &t);
  static uint64_t quad_depth(const quadtree &t);
  static uint64_t hofstadter_q_fuel(uint64_t fuel, uint64_t n);
  static uint64_t hofstadter_q(uint64_t n);
};
