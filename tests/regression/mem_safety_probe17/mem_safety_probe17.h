#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct MemSafetyProbe17 {
  /// Probe 17: Wide tree (4-ary) and complex ownership patterns.
  ///
  /// Attack vectors:
  /// 1. 4-ary tree with 4 unique_ptr children -- more complex frame structs
  /// 2. Functions that use ALL children in computations AND recursive calls
  /// 3. Owned match where one child is used in a closure AND others in
  /// recursive calls (testing pre-extraction with many children)
  /// 4. Mutual-like patterns where different functions process the same tree
  /// differently
  struct qtree {
    // TYPES
    struct QLeaf {};

    struct QNode {
      std::shared_ptr<qtree> a0;
      std::shared_ptr<qtree> a1;
      uint64_t a2;
      std::shared_ptr<qtree> a3;
      std::shared_ptr<qtree> a4;
    };

    using variant_t = std::variant<QLeaf, QNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    qtree() {}

    explicit qtree(QLeaf _v) : v_(_v) {}

    explicit qtree(QNode _v) : v_(std::move(_v)) {}

    static qtree qleaf() { return qtree(QLeaf{}); }

    static qtree qnode(crane::shared_child_slot<qtree> a0,
                       crane::shared_child_slot<qtree> a1, uint64_t a2,
                       crane::shared_child_slot<qtree> a3,
                       crane::shared_child_slot<qtree> a4) {
      return qtree(QNode{a0.take(), a1.take(), a2, a3.take(), a4.take()});
    }

    // MANIPULATORS
    ~qtree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<QLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<QNode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a3 && _alt->a3.use_count() == 1) ||
              (_alt->a4 && _alt->a4.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<qtree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<QNode>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
          if (_alt->a3 && _alt->a3.use_count() == 1) {
            _stack.push_back(std::move(_alt->a3));
          }
          if (_alt->a4 && _alt->a4.use_count() == 1) {
            _stack.push_back(std::move(_alt->a4));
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

    qtree(const qtree &) = default;
    qtree &operator=(const qtree &) = default;
    qtree(qtree &&) = default;
    qtree &operator=(qtree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// TEST 6: Compute a value using ALL children non-recursively, THEN use all
    /// children recursively. Tests frame saving with many unique_ptr fields.
    uint64_t weighted_sum() const {
      const qtree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const qtree *_self;
      };

      struct _after_first_weighted_sum {
        const qtree *b;
        const qtree *c;
        const qtree *d;
        uint64_t local_weight;
      };

      struct _after_second_weighted_sum {
        const qtree *c;
        const qtree *d;
        uint64_t local_weight;
        uint64_t weighted_sum_result;
      };

      struct _after_third_weighted_sum {
        const qtree *d;
        uint64_t local_weight;
        uint64_t weighted_sum_result_0;
        uint64_t weighted_sum_result_1;
      };

      struct _after_fourth_weighted_sum {
        uint64_t local_weight;
        uint64_t weighted_sum_result_0;
        uint64_t weighted_sum_result_1;
        uint64_t weighted_sum_result_2;
      };

      using _frame = std::variant<
          _call, _after_first_weighted_sum, _after_second_weighted_sum,
          _after_third_weighted_sum, _after_fourth_weighted_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<QLeaf>(_self->v())) {
            _result = 0;
          } else {
            const auto &[a, b, v, c, d] = std::get<QNode>(_self->v());
            uint64_t local_weight =
                a->qtree_sum() + UINT64_C(2) * b->qtree_sum() + 3 * v +
                UINT64_C(4) * c->qtree_sum() + UINT64_C(5) * d->qtree_sum();
            _stack.emplace_back(
                _after_first_weighted_sum{b.get(), c.get(), d.get(),
                                          local_weight});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_weighted_sum>(_popped)) {
          const qtree &c = *std::get<_after_first_weighted_sum>(_popped).c;
          const qtree &d = *std::get<_after_first_weighted_sum>(_popped).d;
          auto [b_ptr, _, _, local_weight] =
              std::move(std::get<_after_first_weighted_sum>(_popped));
          _stack.pop_back();
          const qtree &b = *b_ptr;
          _stack.emplace_back(
              _after_second_weighted_sum{&c, &d, local_weight, _result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_weighted_sum>(_popped)) {
          const qtree &d = *std::get<_after_second_weighted_sum>(_popped).d;
          auto [c_ptr, _, local_weight, weighted_sum_result] =
              std::move(std::get<_after_second_weighted_sum>(_popped));
          _stack.pop_back();
          const qtree &c = *c_ptr;
          _stack.emplace_back(_after_third_weighted_sum{
              &d, local_weight, weighted_sum_result, _result});
          _stack.emplace_back(_call{c_ptr});
        } else if (std::holds_alternative<_after_third_weighted_sum>(_popped)) {
          auto [d_ptr, local_weight, weighted_sum_result_0,
                weighted_sum_result_1] =
              std::move(std::get<_after_third_weighted_sum>(_popped));
          _stack.pop_back();
          const qtree &d = *d_ptr;
          _stack.emplace_back(
              _after_fourth_weighted_sum{local_weight, weighted_sum_result_0,
                                         weighted_sum_result_1, _result});
          _stack.emplace_back(_call{d_ptr});
        } else {
          auto [local_weight, weighted_sum_result_0, weighted_sum_result_1,
                weighted_sum_result_2] =
              std::move(std::get<_after_fourth_weighted_sum>(_popped));
          _stack.pop_back();
          _result = local_weight + weighted_sum_result_0 +
                    weighted_sum_result_1 + weighted_sum_result_2 + _result;
        }
      }
      return _result;
    }

    /// TEST 5: Zip two 4-ary trees.
    qtree qtree_zip(const qtree &t2) const {
      const qtree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const qtree *_self;
        const qtree *t2;
      };

      struct _after_first_qtree_zip {
        const qtree *b1;
        uint64_t v1;
        const qtree *c1;
        const qtree *d1;
        const qtree *b2;
        uint64_t v2;
        const qtree *c2;
        const qtree *d2;
      };

      struct _after_second_qtree_zip {
        uint64_t v1;
        const qtree *c1;
        const qtree *d1;
        uint64_t v2;
        const qtree *c2;
        const qtree *d2;
        qtree qtree_zip_result;
      };

      struct _after_third_qtree_zip {
        uint64_t v1;
        const qtree *d1;
        uint64_t v2;
        const qtree *d2;
        qtree qtree_zip_result_0;
        qtree qtree_zip_result_1;
      };

      struct _after_fourth_qtree_zip {
        uint64_t v1;
        uint64_t v2;
        qtree qtree_zip_result_0;
        qtree qtree_zip_result_1;
        qtree qtree_zip_result_2;
      };

      using _frame =
          std::variant<_call, _after_first_qtree_zip, _after_second_qtree_zip,
                       _after_third_qtree_zip, _after_fourth_qtree_zip>;
      qtree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, &t2});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          const qtree &t2 = *std::get<_call>(_popped).t2;
          auto [_self, _] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<QLeaf>(_self->v())) {
            _result = std::move(t2);
          } else {
            const auto &[a1, b1, v1, c1, d1] = std::get<QNode>(_self->v());
            if (std::holds_alternative<QLeaf>(t2.v())) {
              _result = *_self;
            } else {
              const auto &[a2, b2, v2, c2, d2] = std::get<QNode>(t2.v());
              _stack.emplace_back(
                  _after_first_qtree_zip{b1.get(), v1, c1.get(), d1.get(),
                                         b2.get(), v2, c2.get(), d2.get()});
              _stack.emplace_back(_call{a1.get(), a2.get()});
            }
          }
        } else if (std::holds_alternative<_after_first_qtree_zip>(_popped)) {
          const qtree &c1 = *std::get<_after_first_qtree_zip>(_popped).c1;
          const qtree &d1 = *std::get<_after_first_qtree_zip>(_popped).d1;
          const qtree &b2 = *std::get<_after_first_qtree_zip>(_popped).b2;
          const qtree &c2 = *std::get<_after_first_qtree_zip>(_popped).c2;
          const qtree &d2 = *std::get<_after_first_qtree_zip>(_popped).d2;
          auto [b1_ptr, v1, _, _, _, v2, _, _] =
              std::move(std::get<_after_first_qtree_zip>(_popped));
          _stack.pop_back();
          const qtree &b1 = *b1_ptr;
          _stack.emplace_back(_after_second_qtree_zip{v1, &c1, &d1, v2, &c2,
                                                      &d2, std::move(_result)});
          _stack.emplace_back(_call{b1_ptr, &b2});
        } else if (std::holds_alternative<_after_second_qtree_zip>(_popped)) {
          const qtree &d1 = *std::get<_after_second_qtree_zip>(_popped).d1;
          const qtree &c2 = *std::get<_after_second_qtree_zip>(_popped).c2;
          const qtree &d2 = *std::get<_after_second_qtree_zip>(_popped).d2;
          auto [v1, c1_ptr, _, v2, _, _, qtree_zip_result] =
              std::move(std::get<_after_second_qtree_zip>(_popped));
          _stack.pop_back();
          const qtree &c1 = *c1_ptr;
          _stack.emplace_back(_after_third_qtree_zip{
              v1, &d1, v2, &d2, std::move(qtree_zip_result),
              std::move(_result)});
          _stack.emplace_back(_call{c1_ptr, &c2});
        } else if (std::holds_alternative<_after_third_qtree_zip>(_popped)) {
          const qtree &d2 = *std::get<_after_third_qtree_zip>(_popped).d2;
          auto [v1, d1_ptr, v2, _, qtree_zip_result_0, qtree_zip_result_1] =
              std::move(std::get<_after_third_qtree_zip>(_popped));
          _stack.pop_back();
          const qtree &d1 = *d1_ptr;
          _stack.emplace_back(_after_fourth_qtree_zip{
              v1, v2, std::move(qtree_zip_result_0),
              std::move(qtree_zip_result_1), std::move(_result)});
          _stack.emplace_back(_call{d1_ptr, &d2});
        } else {
          auto [v1, v2, qtree_zip_result_0, qtree_zip_result_1,
                qtree_zip_result_2] =
              std::move(std::get<_after_fourth_qtree_zip>(_popped));
          _stack.pop_back();
          _result = qtree::qnode(
              std::move(qtree_zip_result_0), std::move(qtree_zip_result_1),
              v1 + v2, std::move(qtree_zip_result_2), std::move(_result));
        }
      }
      return _result;
    }

    /// TEST 3: Mirror a 4-ary tree (reverse children order).
    qtree qtree_mirror() const {
      const qtree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const qtree *_self;
      };

      struct _after_first_qtree_mirror {
        const qtree *a;
        const qtree *b;
        uint64_t v;
        const qtree *c;
      };

      struct _after_second_qtree_mirror {
        const qtree *a;
        const qtree *b;
        uint64_t v;
        qtree qtree_mirror_result;
      };

      struct _after_third_qtree_mirror {
        const qtree *a;
        uint64_t v;
        qtree qtree_mirror_result_0;
        qtree qtree_mirror_result_1;
      };

      struct _after_fourth_qtree_mirror {
        uint64_t v;
        qtree qtree_mirror_result_0;
        qtree qtree_mirror_result_1;
        qtree qtree_mirror_result_2;
      };

      using _frame = std::variant<
          _call, _after_first_qtree_mirror, _after_second_qtree_mirror,
          _after_third_qtree_mirror, _after_fourth_qtree_mirror>;
      qtree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<QLeaf>(_self->v())) {
            _result = qtree::qleaf();
          } else {
            const auto &[a, b, v, c, d] = std::get<QNode>(_self->v());
            _stack.emplace_back(
                _after_first_qtree_mirror{a.get(), b.get(), v, c.get()});
            _stack.emplace_back(_call{d.get()});
          }
        } else if (std::holds_alternative<_after_first_qtree_mirror>(_popped)) {
          const qtree &a = *std::get<_after_first_qtree_mirror>(_popped).a;
          const qtree &b = *std::get<_after_first_qtree_mirror>(_popped).b;
          auto [_, _, v, c_ptr] =
              std::move(std::get<_after_first_qtree_mirror>(_popped));
          _stack.pop_back();
          const qtree &c = *c_ptr;
          _stack.emplace_back(
              _after_second_qtree_mirror{&a, &b, v, std::move(_result)});
          _stack.emplace_back(_call{c_ptr});
        } else if (std::holds_alternative<_after_second_qtree_mirror>(_popped)) {
          const qtree &a = *std::get<_after_second_qtree_mirror>(_popped).a;
          auto [_, b_ptr, v, qtree_mirror_result] =
              std::move(std::get<_after_second_qtree_mirror>(_popped));
          _stack.pop_back();
          const qtree &b = *b_ptr;
          _stack.emplace_back(_after_third_qtree_mirror{
              &a, v, std::move(qtree_mirror_result), std::move(_result)});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_third_qtree_mirror>(_popped)) {
          auto [a_ptr, v, qtree_mirror_result_0, qtree_mirror_result_1] =
              std::move(std::get<_after_third_qtree_mirror>(_popped));
          _stack.pop_back();
          const qtree &a = *a_ptr;
          _stack.emplace_back(_after_fourth_qtree_mirror{
              v, std::move(qtree_mirror_result_0),
              std::move(qtree_mirror_result_1), std::move(_result)});
          _stack.emplace_back(_call{a_ptr});
        } else {
          auto [v, qtree_mirror_result_0, qtree_mirror_result_1,
                qtree_mirror_result_2] =
              std::move(std::get<_after_fourth_qtree_mirror>(_popped));
          _stack.pop_back();
          _result = qtree::qnode(std::move(qtree_mirror_result_0),
                                 std::move(qtree_mirror_result_1), v,
                                 std::move(qtree_mirror_result_2),
                                 std::move(_result));
        }
      }
      return _result;
    }

    uint64_t qtree_size() const {
      const qtree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const qtree *_self;
      };

      struct _after_first_qtree_size {
        const qtree *b;
        const qtree *c;
        const qtree *d;
      };

      struct _after_second_qtree_size {
        const qtree *c;
        const qtree *d;
        uint64_t qtree_size_result;
      };

      struct _after_third_qtree_size {
        const qtree *d;
        uint64_t qtree_size_result_0;
        uint64_t qtree_size_result_1;
      };

      struct _after_fourth_qtree_size {
        uint64_t qtree_size_result_0;
        uint64_t qtree_size_result_1;
        uint64_t qtree_size_result_2;
      };

      using _frame =
          std::variant<_call, _after_first_qtree_size, _after_second_qtree_size,
                       _after_third_qtree_size, _after_fourth_qtree_size>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<QLeaf>(_self->v())) {
            _result = 0;
          } else {
            const auto &[a, b, _, c, d] = std::get<QNode>(_self->v());
            _stack.emplace_back(
                _after_first_qtree_size{b.get(), c.get(), d.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_qtree_size>(_popped)) {
          const qtree &c = *std::get<_after_first_qtree_size>(_popped).c;
          const qtree &d = *std::get<_after_first_qtree_size>(_popped).d;
          auto [b_ptr, _, _] =
              std::move(std::get<_after_first_qtree_size>(_popped));
          _stack.pop_back();
          const qtree &b = *b_ptr;
          _stack.emplace_back(_after_second_qtree_size{&c, &d, _result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_qtree_size>(_popped)) {
          const qtree &d = *std::get<_after_second_qtree_size>(_popped).d;
          auto [c_ptr, _, qtree_size_result] =
              std::move(std::get<_after_second_qtree_size>(_popped));
          _stack.pop_back();
          const qtree &c = *c_ptr;
          _stack.emplace_back(
              _after_third_qtree_size{&d, qtree_size_result, _result});
          _stack.emplace_back(_call{c_ptr});
        } else if (std::holds_alternative<_after_third_qtree_size>(_popped)) {
          auto [d_ptr, qtree_size_result_0, qtree_size_result_1] =
              std::move(std::get<_after_third_qtree_size>(_popped));
          _stack.pop_back();
          const qtree &d = *d_ptr;
          _stack.emplace_back(_after_fourth_qtree_size{
              qtree_size_result_0, qtree_size_result_1, _result});
          _stack.emplace_back(_call{d_ptr});
        } else {
          auto [qtree_size_result_0, qtree_size_result_1, qtree_size_result_2] =
              std::move(std::get<_after_fourth_qtree_size>(_popped));
          _stack.pop_back();
          _result = UINT64_C(1) + qtree_size_result_0 + qtree_size_result_1 +
                    qtree_size_result_2 + _result;
        }
      }
      return _result;
    }

    uint64_t qtree_depth() const {
      const qtree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const qtree *_self;
      };

      struct _after_first_qtree_depth {
        const qtree *b;
        const qtree *c;
        const qtree *d;
      };

      struct _after_second_qtree_depth {
        const qtree *c;
        const qtree *d;
        uint64_t qtree_depth_result;
      };

      struct _after_third_qtree_depth {
        const qtree *d;
        uint64_t qtree_depth_result_0;
        uint64_t qtree_depth_result_1;
      };

      struct _after_fourth_qtree_depth {
        uint64_t qtree_depth_result_0;
        uint64_t qtree_depth_result_1;
        uint64_t qtree_depth_result_2;
      };

      using _frame = std::variant<
          _call, _after_first_qtree_depth, _after_second_qtree_depth,
          _after_third_qtree_depth, _after_fourth_qtree_depth>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<QLeaf>(_self->v())) {
            _result = 0;
          } else {
            const auto &[a, b, _, c, d] = std::get<QNode>(_self->v());
            _stack.emplace_back(
                _after_first_qtree_depth{b.get(), c.get(), d.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_qtree_depth>(_popped)) {
          const qtree &c = *std::get<_after_first_qtree_depth>(_popped).c;
          const qtree &d = *std::get<_after_first_qtree_depth>(_popped).d;
          auto [b_ptr, _, _] =
              std::move(std::get<_after_first_qtree_depth>(_popped));
          _stack.pop_back();
          const qtree &b = *b_ptr;
          uint64_t da = _result;
          _stack.emplace_back(_after_second_qtree_depth{&c, &d, da});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_qtree_depth>(_popped)) {
          const qtree &d = *std::get<_after_second_qtree_depth>(_popped).d;
          auto [c_ptr, _, da] =
              std::move(std::get<_after_second_qtree_depth>(_popped));
          _stack.pop_back();
          const qtree &c = *c_ptr;
          uint64_t db = _result;
          _stack.emplace_back(_after_third_qtree_depth{&d, da, db});
          _stack.emplace_back(_call{c_ptr});
        } else if (std::holds_alternative<_after_third_qtree_depth>(_popped)) {
          auto [d_ptr, da, db] =
              std::move(std::get<_after_third_qtree_depth>(_popped));
          _stack.pop_back();
          const qtree &d = *d_ptr;
          uint64_t dc = _result;
          _stack.emplace_back(_after_fourth_qtree_depth{da, db, dc});
          _stack.emplace_back(_call{d_ptr});
        } else {
          auto [da, db, dc] =
              std::move(std::get<_after_fourth_qtree_depth>(_popped));
          _stack.pop_back();
          uint64_t m1;
          if (da <= db) {
            m1 = db;
          } else {
            m1 = da;
          }
          uint64_t m2;
          if (dc <= _result) {
            m2 = _result;
          } else {
            m2 = dc;
          }
          _result = UINT64_C(1) + (m1 <= m2 ? m2 : m1);
        }
      }
      return _result;
    }

    uint64_t qtree_sum() const {
      const qtree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const qtree *_self;
      };

      struct _after_first_qtree_sum {
        const qtree *b;
        uint64_t v;
        const qtree *c;
        const qtree *d;
      };

      struct _after_second_qtree_sum {
        uint64_t v;
        const qtree *c;
        const qtree *d;
        uint64_t qtree_sum_result;
      };

      struct _after_third_qtree_sum {
        uint64_t v;
        const qtree *d;
        uint64_t qtree_sum_result_0;
        uint64_t qtree_sum_result_1;
      };

      struct _after_fourth_qtree_sum {
        uint64_t v;
        uint64_t qtree_sum_result_0;
        uint64_t qtree_sum_result_1;
        uint64_t qtree_sum_result_2;
      };

      using _frame =
          std::variant<_call, _after_first_qtree_sum, _after_second_qtree_sum,
                       _after_third_qtree_sum, _after_fourth_qtree_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<QLeaf>(_self->v())) {
            _result = 0;
          } else {
            const auto &[a, b, v, c, d] = std::get<QNode>(_self->v());
            _stack.emplace_back(
                _after_first_qtree_sum{b.get(), v, c.get(), d.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_qtree_sum>(_popped)) {
          const qtree &c = *std::get<_after_first_qtree_sum>(_popped).c;
          const qtree &d = *std::get<_after_first_qtree_sum>(_popped).d;
          auto [b_ptr, v, _, _] =
              std::move(std::get<_after_first_qtree_sum>(_popped));
          _stack.pop_back();
          const qtree &b = *b_ptr;
          _stack.emplace_back(_after_second_qtree_sum{v, &c, &d, _result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_qtree_sum>(_popped)) {
          const qtree &d = *std::get<_after_second_qtree_sum>(_popped).d;
          auto [v, c_ptr, _, qtree_sum_result] =
              std::move(std::get<_after_second_qtree_sum>(_popped));
          _stack.pop_back();
          const qtree &c = *c_ptr;
          _stack.emplace_back(
              _after_third_qtree_sum{v, &d, qtree_sum_result, _result});
          _stack.emplace_back(_call{c_ptr});
        } else if (std::holds_alternative<_after_third_qtree_sum>(_popped)) {
          auto [v, d_ptr, qtree_sum_result_0, qtree_sum_result_1] =
              std::move(std::get<_after_third_qtree_sum>(_popped));
          _stack.pop_back();
          const qtree &d = *d_ptr;
          _stack.emplace_back(_after_fourth_qtree_sum{
              v, qtree_sum_result_0, qtree_sum_result_1, _result});
          _stack.emplace_back(_call{d_ptr});
        } else {
          auto [v, qtree_sum_result_0, qtree_sum_result_1, qtree_sum_result_2] =
              std::move(std::get<_after_fourth_qtree_sum>(_popped));
          _stack.pop_back();
          _result = qtree_sum_result_0 + qtree_sum_result_1 + v +
                    qtree_sum_result_2 + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F> P qtree_rec(P qLeaf, F &&qNode) const {
      return this->template qtree_rect<P>(std::move(qLeaf), qNode);
    }

    template <typename P, typename F> P qtree_rect(P qLeaf, F &&qNode) const {
      const qtree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const qtree *_self;
      };

      struct _after_first_qtree_rect {
        std::shared_ptr<qtree> q0;
        const qtree *q1;
        uint64_t n;
        const qtree *q2;
        const qtree *q3;
      };

      struct _after_second_qtree_rect {
        std::shared_ptr<qtree> q0;
        const qtree *q1;
        uint64_t n;
        const qtree *q2;
        const qtree *q3;
        P qtree_rect_result;
      };

      struct _after_third_qtree_rect {
        std::shared_ptr<qtree> q0;
        const qtree *q1;
        uint64_t n;
        const qtree *q2;
        const qtree *q3;
        P qtree_rect_result_0;
        P qtree_rect_result_1;
      };

      struct _after_fourth_qtree_rect {
        std::shared_ptr<qtree> q0;
        const qtree *q1;
        uint64_t n;
        const qtree *q2;
        const qtree *q3;
        P qtree_rect_result_0;
        P qtree_rect_result_1;
        P qtree_rect_result_2;
      };

      using _frame =
          std::variant<_call, _after_first_qtree_rect, _after_second_qtree_rect,
                       _after_third_qtree_rect, _after_fourth_qtree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<QLeaf>(_self->v())) {
            _result = qLeaf;
          } else {
            const auto &[q0, q1, n, q2, q3] = std::get<QNode>(_self->v());
            _stack.emplace_back(
                _after_first_qtree_rect{q0, q1.get(), n, q2.get(), q3.get()});
            _stack.emplace_back(_call{q0.get()});
          }
        } else if (std::holds_alternative<_after_first_qtree_rect>(_popped)) {
          const qtree &q2 = *std::get<_after_first_qtree_rect>(_popped).q2;
          const qtree &q3 = *std::get<_after_first_qtree_rect>(_popped).q3;
          auto [q0, q1_ptr, n, _, _] =
              std::move(std::get<_after_first_qtree_rect>(_popped));
          _stack.pop_back();
          const qtree &q1 = *q1_ptr;
          _stack.emplace_back(_after_second_qtree_rect{
              std::move(q0), &q1, n, &q2, &q3, std::move(_result)});
          _stack.emplace_back(_call{q1_ptr});
        } else if (std::holds_alternative<_after_second_qtree_rect>(_popped)) {
          const qtree &q1 = *std::get<_after_second_qtree_rect>(_popped).q1;
          const qtree &q3 = *std::get<_after_second_qtree_rect>(_popped).q3;
          auto [q0, _, n, q2_ptr, _, qtree_rect_result] =
              std::move(std::get<_after_second_qtree_rect>(_popped));
          _stack.pop_back();
          const qtree &q2 = *q2_ptr;
          _stack.emplace_back(_after_third_qtree_rect{
              std::move(q0), &q1, n, &q2, &q3, std::move(qtree_rect_result),
              std::move(_result)});
          _stack.emplace_back(_call{q2_ptr});
        } else if (std::holds_alternative<_after_third_qtree_rect>(_popped)) {
          const qtree &q1 = *std::get<_after_third_qtree_rect>(_popped).q1;
          const qtree &q2 = *std::get<_after_third_qtree_rect>(_popped).q2;
          auto [q0, _, n, _, q3_ptr, qtree_rect_result_0, qtree_rect_result_1] =
              std::move(std::get<_after_third_qtree_rect>(_popped));
          _stack.pop_back();
          const qtree &q3 = *q3_ptr;
          _stack.emplace_back(_after_fourth_qtree_rect{
              std::move(q0), &q1, n, &q2, &q3, std::move(qtree_rect_result_0),
              std::move(qtree_rect_result_1), std::move(_result)});
          _stack.emplace_back(_call{q3_ptr});
        } else {
          const qtree &q1 = *std::get<_after_fourth_qtree_rect>(_popped).q1;
          const qtree &q2 = *std::get<_after_fourth_qtree_rect>(_popped).q2;
          const qtree &q3 = *std::get<_after_fourth_qtree_rect>(_popped).q3;
          auto [q0, _, n, _, _, qtree_rect_result_0, qtree_rect_result_1,
                qtree_rect_result_2] =
              std::move(std::get<_after_fourth_qtree_rect>(_popped));
          _stack.pop_back();
          _result =
              qNode(*q0, std::move(qtree_rect_result_0), q1,
                    std::move(qtree_rect_result_1), n, q2,
                    std::move(qtree_rect_result_2), q3, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// TEST 1: Sum of a 4-ary tree. Basic correctness.
  static inline const uint64_t test_qtree_sum = []() {
    qtree t = qtree::qnode(qtree::qnode(qtree::qleaf(), qtree::qleaf(), 1,
                                        qtree::qleaf(), qtree::qleaf()),
                           qtree::qnode(qtree::qleaf(), qtree::qleaf(), 2,
                                        qtree::qleaf(), qtree::qleaf()),
                           10, qtree::qnode(qtree::qleaf(), qtree::qleaf(), 3,
                                            qtree::qleaf(), qtree::qleaf()),
                           qtree::qnode(qtree::qleaf(), qtree::qleaf(), 4,
                                        qtree::qleaf(), qtree::qleaf()));
    return t.qtree_sum();
  }();
  /// TEST 2: Depth of a deep 4-ary tree.
  static inline const uint64_t test_qtree_depth = []() {
    qtree inner = qtree::qnode(qtree::qleaf(), qtree::qleaf(), 1,
                               qtree::qleaf(), qtree::qleaf());
    qtree t = qtree::qnode(inner, qtree::qnode(inner, qtree::qleaf(), 2,
                                               qtree::qleaf(), qtree::qleaf()),
                           3, qtree::qleaf(), qtree::qleaf());
    return t.qtree_depth();
  }();
  static inline const uint64_t test_qtree_mirror = []() {
    qtree t = qtree::qnode(qtree::qnode(qtree::qleaf(), qtree::qleaf(), 1,
                                        qtree::qleaf(), qtree::qleaf()),
                           qtree::qleaf(), 10,
                           qtree::qnode(qtree::qleaf(), qtree::qleaf(), 3,
                                        qtree::qleaf(), qtree::qleaf()),
                           qtree::qleaf());
    return t.qtree_mirror().qtree_sum();
  }();

  /// TEST 4: Flatten a 4-ary tree to a list (inorder traversal). Uses all 4
  /// children in recursive calls + value in list construction.
  template <typename A> struct mylist {
    // TYPES
    struct Mynil {};

    struct Mycons {
      A a0;
      std::shared_ptr<mylist<A>> a1;
    };

    using variant_t = std::variant<Mynil, Mycons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mylist() {}

    explicit mylist(Mynil _v) : v_(_v) {}

    explicit mylist(Mycons _v) : v_(std::move(_v)) {}

    static mylist<A> mynil() { return mylist<A>(Mynil{}); }

    static mylist<A> mycons(A a0, crane::shared_child_slot<mylist<A>> a1) {
      return mylist<A>(Mycons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~mylist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<mylist<A>> {
        if (auto *_alt = std::get_if<Mycons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<mylist<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    mylist(const mylist &) = default;
    mylist &operator=(const mylist &) = default;
    mylist(mylist &&) = default;
    mylist &operator=(mylist &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    mylist<A> myapp(mylist<A> l2) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<mylist<A>> _root{};
      std::shared_ptr<mylist<A>> *_write = nullptr;
      const mylist<A> *cur = this;
      while (const auto *m = std::get_if<Mycons>(&cur->v())) {
        const auto &[x, xs] = *m;
        auto _cell = Mycons(x, nullptr);
        mylist<A> &_node =
            _write ? *(*_write = std::make_shared<mylist<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Mycons>(_node.v_mut()).a1;
        cur = xs.get();
      }
      auto _value = std::move(l2);
      (_write ? *(*_write = std::make_shared<mylist<A>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    template <typename T1, typename F>
    T1 mylist_rec(T1 mynil0, F &&mycons0) const {
      return this->template mylist_rect<T1>(std::move(mynil0), mycons0);
    }

    template <typename T1, typename F>
    T1 mylist_rect(T1 mynil0, F &&mycons0) const {
      const mylist<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const mylist<A> *_self;
      };

      struct _after_mylist_rect {
        A a;
        std::shared_ptr<mylist<A>> m0;
      };

      using _frame = std::variant<_call, _after_mylist_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Mynil>(_self->v())) {
            _result = mynil0;
          } else {
            const auto &[a, m0] = std::get<Mycons>(_self->v());
            _stack.emplace_back(_after_mylist_rect{a, m0});
            _stack.emplace_back(_call{m0.get()});
          }
        } else {
          auto [a, m0] = std::move(std::get<_after_mylist_rect>(_popped));
          _stack.pop_back();
          _result = mycons0(a, *m0, std::move(_result));
        }
      }
      return _result;
    }
  };

  static uint64_t sum_list(const mylist<uint64_t> &l);
  static mylist<uint64_t> qtree_flatten(const qtree &t);
  static inline const uint64_t test_qtree_flatten = []() {
    qtree t = qtree::qnode(qtree::qnode(qtree::qleaf(), qtree::qleaf(), 1,
                                        qtree::qleaf(), qtree::qleaf()),
                           qtree::qnode(qtree::qleaf(), qtree::qleaf(), 2,
                                        qtree::qleaf(), qtree::qleaf()),
                           5, qtree::qnode(qtree::qleaf(), qtree::qleaf(), 3,
                                           qtree::qleaf(), qtree::qleaf()),
                           qtree::qnode(qtree::qleaf(), qtree::qleaf(), 4,
                                        qtree::qleaf(), qtree::qleaf()));
    return sum_list(qtree_flatten(t));
  }();
  static inline const uint64_t test_qtree_zip = []() {
    qtree t1 = qtree::qnode(qtree::qleaf(), qtree::qleaf(), 10, qtree::qleaf(),
                            qtree::qleaf());
    qtree t2 = qtree::qnode(qtree::qleaf(), qtree::qleaf(), 20, qtree::qleaf(),
                            qtree::qleaf());
    return t1.qtree_zip(std::move(t2)).qtree_sum();
  }();
  static inline const uint64_t test_weighted = []() {
    qtree t = qtree::qnode(qtree::qnode(qtree::qleaf(), qtree::qleaf(), 1,
                                        qtree::qleaf(), qtree::qleaf()),
                           qtree::qnode(qtree::qleaf(), qtree::qleaf(), 2,
                                        qtree::qleaf(), qtree::qleaf()),
                           3, qtree::qnode(qtree::qleaf(), qtree::qleaf(), 4,
                                           qtree::qleaf(), qtree::qleaf()),
                           qtree::qnode(qtree::qleaf(), qtree::qleaf(), 5,
                                        qtree::qleaf(), qtree::qleaf()));
    return t.weighted_sum();
  }();
  /// TEST 7: Build a 4-ary tree programmatically and check.
  static qtree make_qtree(uint64_t n);
  static inline const uint64_t test_make_qtree = make_qtree(4).qtree_sum();
  /// TEST 8: Two-pass on a 4-ary tree: flatten then sum vs direct sum.
  static inline const uint64_t test_two_pass_qtree = []() {
    qtree t = qtree::qnode(qtree::qnode(qtree::qleaf(), qtree::qleaf(), 1,
                                        qtree::qleaf(), qtree::qleaf()),
                           qtree::qnode(qtree::qleaf(), qtree::qleaf(), 2,
                                        qtree::qleaf(), qtree::qleaf()),
                           5, qtree::qnode(qtree::qleaf(), qtree::qleaf(), 3,
                                           qtree::qleaf(), qtree::qleaf()),
                           qtree::qnode(qtree::qleaf(), qtree::qleaf(), 4,
                                        qtree::qleaf(), qtree::qleaf()));
    return sum_list(qtree_flatten(t)) + t.qtree_sum();
  }();
};
