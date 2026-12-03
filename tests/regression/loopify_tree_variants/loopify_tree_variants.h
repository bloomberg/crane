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

struct LoopifyTreeVariants {
  struct ternary {
    // TYPES
    struct TLeaf {};

    struct TNode {
      std::shared_ptr<ternary> a0;
      uint64_t a1;
      std::shared_ptr<ternary> a2;
      std::shared_ptr<ternary> a3;
    };

    using variant_t = std::variant<TLeaf, TNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ternary() {}

    explicit ternary(TLeaf _v) : v_(_v) {}

    explicit ternary(TNode _v) : v_(std::move(_v)) {}

    static ternary tleaf() { return ternary(TLeaf{}); }

    static ternary tnode(crane::shared_child_slot<ternary> a0, uint64_t a1,
                         crane::shared_child_slot<ternary> a2,
                         crane::shared_child_slot<ternary> a3) {
      return ternary(TNode{a0.take(), a1, a2.take(), a3.take()});
    }

    // MANIPULATORS
    ~ternary() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<TLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<TNode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1) ||
              (_alt->a3 && _alt->a3.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ternary>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<TNode>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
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

    ternary(const ternary &) = default;
    ternary &operator=(const ternary &) = default;
    ternary(ternary &&) = default;
    ternary &operator=(ternary &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t ternary_count() const {
      const ternary *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ternary *_self;
      };

      struct _after_first_ternary_count {
        const ternary *m;
        const ternary *r;
      };

      struct _after_second_ternary_count {
        const ternary *r;
        uint64_t ternary_count_result;
      };

      struct _after_third_ternary_count {
        uint64_t ternary_count_result_0;
        uint64_t ternary_count_result_1;
      };

      using _frame =
          std::variant<_call, _after_first_ternary_count,
                       _after_second_ternary_count, _after_third_ternary_count>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<TLeaf>(_self->v())) {
            _result = 0;
          } else {
            const auto &[l, _, m, r] = std::get<TNode>(_self->v());
            _stack.emplace_back(_after_first_ternary_count{m.get(), r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_ternary_count>(_popped)) {
          const ternary &r = *std::get<_after_first_ternary_count>(_popped).r;
          auto [m_ptr, _] =
              std::move(std::get<_after_first_ternary_count>(_popped));
          _stack.pop_back();
          const ternary &m = *m_ptr;
          _stack.emplace_back(_after_second_ternary_count{&r, _result});
          _stack.emplace_back(_call{m_ptr});
        } else if (std::holds_alternative<_after_second_ternary_count>(_popped)) {
          auto [r_ptr, ternary_count_result] =
              std::move(std::get<_after_second_ternary_count>(_popped));
          _stack.pop_back();
          const ternary &r = *r_ptr;
          _stack.emplace_back(
              _after_third_ternary_count{ternary_count_result, _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [ternary_count_result_0, ternary_count_result_1] =
              std::move(std::get<_after_third_ternary_count>(_popped));
          _stack.pop_back();
          _result = UINT64_C(1) + ternary_count_result_0 +
                    ternary_count_result_1 + _result;
        }
      }
      return _result;
    }

    uint64_t ternary_sum() const {
      const ternary *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ternary *_self;
      };

      struct _after_first_ternary_sum {
        uint64_t x;
        const ternary *m;
        const ternary *r;
      };

      struct _after_second_ternary_sum {
        uint64_t x;
        const ternary *r;
        uint64_t ternary_sum_result;
      };

      struct _after_third_ternary_sum {
        uint64_t x;
        uint64_t ternary_sum_result_0;
        uint64_t ternary_sum_result_1;
      };

      using _frame =
          std::variant<_call, _after_first_ternary_sum,
                       _after_second_ternary_sum, _after_third_ternary_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<TLeaf>(_self->v())) {
            _result = 0;
          } else {
            const auto &[l, x, m, r] = std::get<TNode>(_self->v());
            _stack.emplace_back(_after_first_ternary_sum{x, m.get(), r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_ternary_sum>(_popped)) {
          const ternary &r = *std::get<_after_first_ternary_sum>(_popped).r;
          auto [x, m_ptr, _] =
              std::move(std::get<_after_first_ternary_sum>(_popped));
          _stack.pop_back();
          const ternary &m = *m_ptr;
          _stack.emplace_back(_after_second_ternary_sum{x, &r, _result});
          _stack.emplace_back(_call{m_ptr});
        } else if (std::holds_alternative<_after_second_ternary_sum>(_popped)) {
          auto [x, r_ptr, ternary_sum_result] =
              std::move(std::get<_after_second_ternary_sum>(_popped));
          _stack.pop_back();
          const ternary &r = *r_ptr;
          _stack.emplace_back(
              _after_third_ternary_sum{x, ternary_sum_result, _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, ternary_sum_result_0, ternary_sum_result_1] =
              std::move(std::get<_after_third_ternary_sum>(_popped));
          _stack.pop_back();
          _result = ternary_sum_result_0 + x + ternary_sum_result_1 + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F> P ternary_rec(P tLeaf, F &&tNode) const {
      return this->template ternary_rect<P>(std::move(tLeaf), tNode);
    }

    template <typename P, typename F> P ternary_rect(P tLeaf, F &&tNode) const {
      const ternary *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ternary *_self;
      };

      struct _after_first_ternary_rect {
        std::shared_ptr<ternary> t0;
        uint64_t n;
        const ternary *t1;
        const ternary *t2;
      };

      struct _after_second_ternary_rect {
        std::shared_ptr<ternary> t0;
        uint64_t n;
        const ternary *t1;
        const ternary *t2;
        P ternary_rect_result;
      };

      struct _after_third_ternary_rect {
        std::shared_ptr<ternary> t0;
        uint64_t n;
        const ternary *t1;
        const ternary *t2;
        P ternary_rect_result_0;
        P ternary_rect_result_1;
      };

      using _frame =
          std::variant<_call, _after_first_ternary_rect,
                       _after_second_ternary_rect, _after_third_ternary_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<TLeaf>(_self->v())) {
            _result = tLeaf;
          } else {
            const auto &[t0, n, t1, t2] = std::get<TNode>(_self->v());
            _stack.emplace_back(
                _after_first_ternary_rect{t0, n, t1.get(), t2.get()});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (std::holds_alternative<_after_first_ternary_rect>(_popped)) {
          const ternary &t2 = *std::get<_after_first_ternary_rect>(_popped).t2;
          auto [t0, n, t1_ptr, _] =
              std::move(std::get<_after_first_ternary_rect>(_popped));
          _stack.pop_back();
          const ternary &t1 = *t1_ptr;
          _stack.emplace_back(_after_second_ternary_rect{
              std::move(t0), n, &t1, &t2, std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else if (std::holds_alternative<_after_second_ternary_rect>(_popped)) {
          const ternary &t1 = *std::get<_after_second_ternary_rect>(_popped).t1;
          auto [t0, n, _, t2_ptr, ternary_rect_result] =
              std::move(std::get<_after_second_ternary_rect>(_popped));
          _stack.pop_back();
          const ternary &t2 = *t2_ptr;
          _stack.emplace_back(_after_third_ternary_rect{
              std::move(t0), n, &t1, &t2, std::move(ternary_rect_result),
              std::move(_result)});
          _stack.emplace_back(_call{t2_ptr});
        } else {
          const ternary &t1 = *std::get<_after_third_ternary_rect>(_popped).t1;
          const ternary &t2 = *std::get<_after_third_ternary_rect>(_popped).t2;
          auto [t0, n, _, _, ternary_rect_result_0, ternary_rect_result_1] =
              std::move(std::get<_after_third_ternary_rect>(_popped));
          _stack.pop_back();
          _result =
              tNode(*t0, std::move(ternary_rect_result_0), n, t1,
                    std::move(ternary_rect_result_1), t2, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct quadtree {
    // TYPES
    struct QLeaf {
      uint64_t a0;
    };

    struct Quad {
      std::shared_ptr<quadtree> a0;
      std::shared_ptr<quadtree> a1;
      std::shared_ptr<quadtree> a2;
      std::shared_ptr<quadtree> a3;
    };

    using variant_t = std::variant<QLeaf, Quad>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    quadtree() {}

    explicit quadtree(QLeaf _v) : v_(std::move(_v)) {}

    explicit quadtree(Quad _v) : v_(std::move(_v)) {}

    static quadtree qleaf(uint64_t a0) { return quadtree(QLeaf{a0}); }

    static quadtree quad(crane::shared_child_slot<quadtree> a0,
                         crane::shared_child_slot<quadtree> a1,
                         crane::shared_child_slot<quadtree> a2,
                         crane::shared_child_slot<quadtree> a3) {
      return quadtree(Quad{a0.take(), a1.take(), a2.take(), a3.take()});
    }

    // MANIPULATORS
    ~quadtree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<QLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Quad>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1) ||
              (_alt->a3 && _alt->a3.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<quadtree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Quad>(&_v)) {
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

    uint64_t quad_sum() const {
      const quadtree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const quadtree *_self;
      };

      struct _after_first_quad_sum {
        const quadtree *ne;
        const quadtree *sw;
        const quadtree *se;
      };

      struct _after_second_quad_sum {
        const quadtree *sw;
        const quadtree *se;
        uint64_t quad_sum_result;
      };

      struct _after_third_quad_sum {
        const quadtree *se;
        uint64_t quad_sum_result_0;
        uint64_t quad_sum_result_1;
      };

      struct _after_fourth_quad_sum {
        uint64_t quad_sum_result_0;
        uint64_t quad_sum_result_1;
        uint64_t quad_sum_result_2;
      };

      using _frame =
          std::variant<_call, _after_first_quad_sum, _after_second_quad_sum,
                       _after_third_quad_sum, _after_fourth_quad_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<QLeaf>(_self->v())) {
            const auto &[x] = std::get<QLeaf>(_self->v());
            _result = std::move(x);
          } else {
            const auto &[nw, ne, sw, se] = std::get<Quad>(_self->v());
            _stack.emplace_back(
                _after_first_quad_sum{ne.get(), sw.get(), se.get()});
            _stack.emplace_back(_call{nw.get()});
          }
        } else if (std::holds_alternative<_after_first_quad_sum>(_popped)) {
          const quadtree &sw = *std::get<_after_first_quad_sum>(_popped).sw;
          const quadtree &se = *std::get<_after_first_quad_sum>(_popped).se;
          auto [ne_ptr, _, _] =
              std::move(std::get<_after_first_quad_sum>(_popped));
          _stack.pop_back();
          const quadtree &ne = *ne_ptr;
          _stack.emplace_back(_after_second_quad_sum{&sw, &se, _result});
          _stack.emplace_back(_call{ne_ptr});
        } else if (std::holds_alternative<_after_second_quad_sum>(_popped)) {
          const quadtree &se = *std::get<_after_second_quad_sum>(_popped).se;
          auto [sw_ptr, _, quad_sum_result] =
              std::move(std::get<_after_second_quad_sum>(_popped));
          _stack.pop_back();
          const quadtree &sw = *sw_ptr;
          _stack.emplace_back(
              _after_third_quad_sum{&se, quad_sum_result, _result});
          _stack.emplace_back(_call{sw_ptr});
        } else if (std::holds_alternative<_after_third_quad_sum>(_popped)) {
          auto [se_ptr, quad_sum_result_0, quad_sum_result_1] =
              std::move(std::get<_after_third_quad_sum>(_popped));
          _stack.pop_back();
          const quadtree &se = *se_ptr;
          _stack.emplace_back(
              _after_fourth_quad_sum{quad_sum_result_0, quad_sum_result_1,
                                     _result});
          _stack.emplace_back(_call{se_ptr});
        } else {
          auto [quad_sum_result_0, quad_sum_result_1, quad_sum_result_2] =
              std::move(std::get<_after_fourth_quad_sum>(_popped));
          _stack.pop_back();
          _result = quad_sum_result_0 + quad_sum_result_1 + quad_sum_result_2 +
                    _result;
        }
      }
      return _result;
    }

    template <typename P, typename F, typename G>
    P quadtree_rec(F &&qLeaf, G &&quad) const {
      return this->template quadtree_rect<P>(qLeaf, quad);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P quadtree_rect(F &&qLeaf, G &&quad) const {
      const quadtree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const quadtree *_self;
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
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<QLeaf>(_self->v())) {
            const auto &[n] = std::get<QLeaf>(_self->v());
            _result = qLeaf(n);
          } else {
            const auto &[q0, q1, q2, q3] = std::get<Quad>(_self->v());
            _stack.emplace_back(
                _after_first_quadtree_rect{q0, q1.get(), q2.get(), q3.get()});
            _stack.emplace_back(_call{q0.get()});
          }
        } else if (std::holds_alternative<_after_first_quadtree_rect>(_popped)) {
          const quadtree &q2 =
              *std::get<_after_first_quadtree_rect>(_popped).q2;
          const quadtree &q3 =
              *std::get<_after_first_quadtree_rect>(_popped).q3;
          auto [q0, q1_ptr, _, _] =
              std::move(std::get<_after_first_quadtree_rect>(_popped));
          _stack.pop_back();
          const quadtree &q1 = *q1_ptr;
          _stack.emplace_back(_after_second_quadtree_rect{
              std::move(q0), &q1, &q2, &q3, std::move(_result)});
          _stack.emplace_back(_call{q1_ptr});
        } else if (std::holds_alternative<_after_second_quadtree_rect>(_popped)) {
          const quadtree &q1 =
              *std::get<_after_second_quadtree_rect>(_popped).q1;
          const quadtree &q3 =
              *std::get<_after_second_quadtree_rect>(_popped).q3;
          auto [q0, _, q2_ptr, _, quadtree_rect_result] =
              std::move(std::get<_after_second_quadtree_rect>(_popped));
          _stack.pop_back();
          const quadtree &q2 = *q2_ptr;
          _stack.emplace_back(_after_third_quadtree_rect{
              std::move(q0), &q1, &q2, &q3, std::move(quadtree_rect_result),
              std::move(_result)});
          _stack.emplace_back(_call{q2_ptr});
        } else if (std::holds_alternative<_after_third_quadtree_rect>(_popped)) {
          const quadtree &q1 =
              *std::get<_after_third_quadtree_rect>(_popped).q1;
          const quadtree &q2 =
              *std::get<_after_third_quadtree_rect>(_popped).q2;
          auto [q0, _, _, q3_ptr, quadtree_rect_result_0,
                quadtree_rect_result_1] =
              std::move(std::get<_after_third_quadtree_rect>(_popped));
          _stack.pop_back();
          const quadtree &q3 = *q3_ptr;
          _stack.emplace_back(_after_fourth_quadtree_rect{
              std::move(q0), &q1, &q2, &q3, std::move(quadtree_rect_result_0),
              std::move(quadtree_rect_result_1), std::move(_result)});
          _stack.emplace_back(_call{q3_ptr});
        } else {
          const quadtree &q1 =
              *std::get<_after_fourth_quadtree_rect>(_popped).q1;
          const quadtree &q2 =
              *std::get<_after_fourth_quadtree_rect>(_popped).q2;
          const quadtree &q3 =
              *std::get<_after_fourth_quadtree_rect>(_popped).q3;
          auto [q0, _, _, _, quadtree_rect_result_0, quadtree_rect_result_1,
                quadtree_rect_result_2] =
              std::move(std::get<_after_fourth_quadtree_rect>(_popped));
          _stack.pop_back();
          _result =
              quad(*q0, std::move(quadtree_rect_result_0), q1,
                   std::move(quadtree_rect_result_1), q2,
                   std::move(quadtree_rect_result_2), q3, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct leaf_tree {
    // TYPES
    struct LLeaf {
      uint64_t a0;
    };

    struct LNode {
      std::shared_ptr<leaf_tree> a0;
      std::shared_ptr<leaf_tree> a1;
    };

    using variant_t = std::variant<LLeaf, LNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    leaf_tree() {}

    explicit leaf_tree(LLeaf _v) : v_(std::move(_v)) {}

    explicit leaf_tree(LNode _v) : v_(std::move(_v)) {}

    static leaf_tree lleaf(uint64_t a0) { return leaf_tree(LLeaf{a0}); }

    static leaf_tree lnode(crane::shared_child_slot<leaf_tree> a0,
                           crane::shared_child_slot<leaf_tree> a1) {
      return leaf_tree(LNode{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~leaf_tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<LLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<LNode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<leaf_tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<LNode>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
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

    leaf_tree(const leaf_tree &) = default;
    leaf_tree &operator=(const leaf_tree &) = default;
    leaf_tree(leaf_tree &&) = default;
    leaf_tree &operator=(leaf_tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t leaf_tree_max() const {
      const leaf_tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const leaf_tree *_self;
      };

      struct _after_first_leaf_tree_max {
        const leaf_tree *r;
      };

      struct _after_second_leaf_tree_max {
        uint64_t leaf_tree_max_result;
      };

      using _frame = std::variant<_call, _after_first_leaf_tree_max,
                                  _after_second_leaf_tree_max>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<LLeaf>(_self->v())) {
            const auto &[x] = std::get<LLeaf>(_self->v());
            _result = std::move(x);
          } else {
            const auto &[l, r] = std::get<LNode>(_self->v());
            _stack.emplace_back(_after_first_leaf_tree_max{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_leaf_tree_max>(_popped)) {
          auto [r_ptr] =
              std::move(std::get<_after_first_leaf_tree_max>(_popped));
          _stack.pop_back();
          const leaf_tree &r = *r_ptr;
          uint64_t lmax = _result;
          _stack.emplace_back(_after_second_leaf_tree_max{lmax});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [lmax] =
              std::move(std::get<_after_second_leaf_tree_max>(_popped));
          _stack.pop_back();
          uint64_t rmax = _result;
          if (lmax < rmax) {
            _result = rmax;
          } else {
            _result = lmax;
          }
        }
      }
      return _result;
    }

    uint64_t leaf_tree_sum() const {
      const leaf_tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const leaf_tree *_self;
      };

      struct _after_first_leaf_tree_sum {
        const leaf_tree *r;
      };

      struct _after_second_leaf_tree_sum {
        uint64_t leaf_tree_sum_result;
      };

      using _frame = std::variant<_call, _after_first_leaf_tree_sum,
                                  _after_second_leaf_tree_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<LLeaf>(_self->v())) {
            const auto &[x] = std::get<LLeaf>(_self->v());
            _result = std::move(x);
          } else {
            const auto &[l, r] = std::get<LNode>(_self->v());
            _stack.emplace_back(_after_first_leaf_tree_sum{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_leaf_tree_sum>(_popped)) {
          auto [r_ptr] =
              std::move(std::get<_after_first_leaf_tree_sum>(_popped));
          _stack.pop_back();
          const leaf_tree &r = *r_ptr;
          _stack.emplace_back(_after_second_leaf_tree_sum{_result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [leaf_tree_sum_result] =
              std::move(std::get<_after_second_leaf_tree_sum>(_popped));
          _stack.pop_back();
          _result = leaf_tree_sum_result + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F, typename G>
    P leaf_tree_rec(F &&lLeaf, G &&lNode) const {
      return this->template leaf_tree_rect<P>(lLeaf, lNode);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P leaf_tree_rect(F &&lLeaf, G &&lNode) const {
      const leaf_tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const leaf_tree *_self;
      };

      struct _after_first_leaf_tree_rect {
        std::shared_ptr<leaf_tree> l0;
        const leaf_tree *l1;
      };

      struct _after_second_leaf_tree_rect {
        std::shared_ptr<leaf_tree> l0;
        const leaf_tree *l1;
        P leaf_tree_rect_result;
      };

      using _frame = std::variant<_call, _after_first_leaf_tree_rect,
                                  _after_second_leaf_tree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<LLeaf>(_self->v())) {
            const auto &[n] = std::get<LLeaf>(_self->v());
            _result = lLeaf(n);
          } else {
            const auto &[l0, l1] = std::get<LNode>(_self->v());
            _stack.emplace_back(_after_first_leaf_tree_rect{l0, l1.get()});
            _stack.emplace_back(_call{l0.get()});
          }
        } else if (std::holds_alternative<_after_first_leaf_tree_rect>(_popped)) {
          auto [l0, l1_ptr] =
              std::move(std::get<_after_first_leaf_tree_rect>(_popped));
          _stack.pop_back();
          const leaf_tree &l1 = *l1_ptr;
          _stack.emplace_back(_after_second_leaf_tree_rect{std::move(l0), &l1,
                                                           std::move(_result)});
          _stack.emplace_back(_call{l1_ptr});
        } else {
          const leaf_tree &l1 =
              *std::get<_after_second_leaf_tree_rect>(_popped).l1;
          auto [l0, _, leaf_tree_rect_result] =
              std::move(std::get<_after_second_leaf_tree_rect>(_popped));
          _stack.pop_back();
          _result = lNode(*l0, std::move(leaf_tree_rect_result), l1,
                          std::move(_result));
        }
      }
      return _result;
    }
  };
};
