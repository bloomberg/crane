#pragma once
/// @file
/// Crane bug: a reference from a nested module to an outer definition is
/// printed with the shortest path that names it from the outer scope,
/// without checking what that path names where it is printed.
/// - <tt>Sub\.f n := 2 * OuterMemberShadowedByNested\.f n</tt> is emitted
/// inside
/// `Sub` as `2 * f(n)`: `Sub::f` calling itself.  Clang notices only
/// because of `-Winfinite-recursion` under `-Werror`.
/// - <tt>Sub\.k := OuterMemberShadowedByNested\.k + 1</tt> is emitted as
/// `static inline const uint64_t k = (k + 1);`, which initialises `k`
/// from itself, silently.
/// - A module `Node` next to a constructor `Node`: inside the methodified
/// `sum`, <tt>Node\.bonus</tt> is printed as `Node::bonus`, which names the
/// constructor's struct `tree::Node`.

#include "crane_fn.h"
#include "fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct OuterMemberShadowedByNested {
  static uint64_t f(uint64_t n);
  static constexpr uint64_t k = 10;

  struct Sub {
    static uint64_t f(uint64_t n);
    static inline const uint64_t k =
        OuterMemberShadowedByNested::k + UINT64_C(1);
  };

  static inline const uint64_t shadowed = Sub::f(UINT64_C(3)) + Sub::k;

  struct Node {
    static constexpr uint64_t bonus = 7;
  };

  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree> a0;
      uint64_t a1;
      std::shared_ptr<tree> a2;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(_v) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf() { return tree(Leaf{}); }

    static tree node(crane::shared_child_slot<tree> a0, uint64_t a1,
                     crane::shared_child_slot<tree> a2) {
      return tree(Node{a0.take(), a1, a2.take()});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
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

    tree(const tree &) = default;
    tree &operator=(const tree &) = default;
    tree(tree &&) = default;
    tree &operator=(tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t sum() const {
      const tree *_self = this;

      // Explicit stack replaces the non-tail recursion of sum: _call frames are
      // pending calls, _after frames resume a caller.
      struct _call {
        const tree *_self;
      };

      struct _after_sum_in_Node {
        uint64_t a1;
        const tree *a2;
      };

      struct _after_sum_in_Node_2 {
        uint64_t a1;
        uint64_t _tmp2;
      };

      using _frame =
          std::variant<_call, _after_sum_in_Node, _after_sum_in_Node_2>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto _f = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const tree *_self = _f._self;
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree::Leaf>(_sv.v())) {
            _result = OuterMemberShadowedByNested::Node::bonus;
          } else {
            const auto &[a0, a1, a2] = std::get<typename tree::Node>(_sv.v());
            _stack.emplace_back(_after_sum_in_Node{a1, crane_raw(a2)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (std::holds_alternative<_after_sum_in_Node>(_popped)) {
          auto _f = std::move(std::get<_after_sum_in_Node>(_popped));
          _stack.pop_back();
          uint64_t a1 = _f.a1;
          const tree &a2 = *_f.a2;
          _stack.emplace_back(_after_sum_in_Node_2{a1, _result});
          _stack.emplace_back(_call{_f.a2});
        } else {
          auto _f = std::move(std::get<_after_sum_in_Node_2>(_popped));
          _stack.pop_back();
          uint64_t a1 = _f.a1;
          _result = _f._tmp2 + a1 + _result;
        }
      }
      return _result;
    }

    template <typename T1, typename F1> T1 tree_rec(T1 f0, F1 &&f1) const {
      return this->template tree_rect<T1>(std::move(f0), f1);
    }

    template <typename T1, typename F1> T1 tree_rect(T1 f0, F1 &&f1) const {
      const tree *_self = this;

      // Explicit stack replaces the non-tail recursion of tree_rect: _call
      // frames are pending calls, _after frames resume a caller.
      struct _call {
        const tree *_self;
      };

      struct _after_tree_rect_in_Node {
        std::shared_ptr<tree> a0;
        uint64_t a1;
        const tree *a2;
      };

      struct _after_tree_rect_in_Node_2 {
        std::shared_ptr<tree> a0;
        uint64_t a1;
        const tree *a2;
        T1 _tmp2;
      };

      using _frame = std::variant<_call, _after_tree_rect_in_Node,
                                  _after_tree_rect_in_Node_2>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto _f = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const tree *_self = _f._self;
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree::Leaf>(_sv.v())) {
            _result = f0;
          } else {
            const auto &[a0, a1, a2] = std::get<typename tree::Node>(_sv.v());
            _stack.emplace_back(_after_tree_rect_in_Node{a0, a1,
                                                         crane_raw(a2)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (std::holds_alternative<_after_tree_rect_in_Node>(_popped)) {
          auto _f = std::move(std::get<_after_tree_rect_in_Node>(_popped));
          _stack.pop_back();
          std::shared_ptr<tree> a0 = std::move(_f.a0);
          uint64_t a1 = _f.a1;
          const tree &a2 = *_f.a2;
          _stack.emplace_back(_after_tree_rect_in_Node_2{std::move(a0), a1, &a2,
                                                         std::move(_result)});
          _stack.emplace_back(_call{_f.a2});
        } else {
          auto _f = std::move(std::get<_after_tree_rect_in_Node_2>(_popped));
          _stack.pop_back();
          std::shared_ptr<tree> a0 = std::move(_f.a0);
          uint64_t a1 = _f.a1;
          const tree &a2 = *_f.a2;
          _result = f1(*a0, std::move(_f._tmp2), a1, a2, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct reader {
    // DATA
    crane::fn<uint64_t(uint64_t)> a0;

    // ACCESSORS
    reader clone() const { return {a0}; }

    // CREATORS
    static reader reader0(crane::fn<uint64_t(uint64_t)> a0) {
      return {std::move(a0)};
    }

    template <typename T1, typename F0> T1 reader_rec(F0 &&f0) const {
      return this->template reader_rect<T1>(f0);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &,
                                     const crane::fn<uint64_t(uint64_t)> &>
    T1 reader_rect(F0 &&f0) const {
      const auto &[a0] = *this;
      return f0(a0);
    }
  };

  static reader read_with(tree t);
  static inline const uint64_t with_bonus =
      tree::node(tree::leaf(), UINT64_C(1), tree::leaf()).sum() + []() {
        const auto &_sv = read_with(tree::leaf());
        const auto &[a0] = _sv;
        return a0(UINT64_C(0));
      }();
};
