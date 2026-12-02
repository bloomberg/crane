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

struct MoveSafety {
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

    /// TEST 4: Partial application followed by identity function that takes by
    /// value (returns its argument).
    tree tree_id() const { return *this; }

    /// A function that stores its tree argument inside a constructor. This
    /// causes the parameter to be passed by value (it "escapes").
    tree wrap_tree() const {
      return tree::node(crane::shared_child(this), UINT64_C(0), tree::leaf());
    }

    uint64_t sum_values(uint64_t x) const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        return x;
      } else {
        const auto &[l, v, r] = std::get<tree::Node>(this->v());
        auto &&_sv0 = *l;
        if (std::holds_alternative<tree::Leaf>(_sv0.v())) {
          return v + x;
        } else {
          const auto &[_, lv, _] = std::get<tree::Node>(_sv0.v());
          auto &&_sv1 = *r;
          if (std::holds_alternative<tree::Leaf>(_sv1.v())) {
            return lv + x;
          } else {
            const auto &[_, rv, _] = std::get<tree::Node>(_sv1.v());
            return lv + rv + v + x;
          }
        }
      }
    }

    template <typename P, typename F1> P tree_rec(P f, F1 &&f0) const {
      return this->template tree_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P tree_rect(P f, F1 &&f0) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tree_rect.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_rect {
        std::shared_ptr<tree> t0;
        uint64_t n;
        const tree *t1;
      };

      struct _after_second_tree_rect {
        std::shared_ptr<tree> t0;
        uint64_t n;
        const tree *t1;
        P tree_rect_result;
      };

      using _frame =
          std::variant<_call, _after_first_tree_rect, _after_second_tree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[t0, n, t1] = std::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_tree_rect{t0, n, t1.get()});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [t0, n, t1_ptr] =
              std::move(std::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _stack.emplace_back(_after_second_tree_rect{std::move(t0), n, &t1,
                                                      std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else {
          auto [t0, n, t1_ptr, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _result =
              f0(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// A wrapper for closures.
  struct fn_box {
    // DATA
    crane::fn<uint64_t(uint64_t)> a0;

    // ACCESSORS
    fn_box clone() const { return {a0}; }

    // CREATORS
    static fn_box box(crane::fn<uint64_t(uint64_t)> a0) {
      return {std::move(a0)};
    }

    uint64_t apply_box(uint64_t x) const {
      const auto &[f] = *this;
      return f(x);
    }

    template <typename P, typename F0> P fn_box_rec(F0 &&f) const {
      return this->template fn_box_rect<P>(f);
    }

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &,
                                     const crane::fn<uint64_t(uint64_t)> &>
    P fn_box_rect(F0 &&f) const {
      const auto &[n] = *this;
      return f(n);
    }
  };

  /// TEST 1: Partial application + function taking by value. The `&` lambda
  /// from partial application captures t by reference. Then wrap_tree takes t
  /// by value, so std::move(t) is generated. The lambda then holds a dangling
  /// reference.
  static inline const uint64_t bug_partial_then_wrap = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                        UINT64_C(20),
                        tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    return t.sum_values(UINT64_C(99));
  }();
  /// TEST 2: Store partial application in a Box. If the eta-expanded lambda
  /// uses `&` capture, the Box will hold a dangling reference after the
  /// function returns.
  static fn_box make_box(tree t);
  static inline const uint64_t bug_box_escape = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                        UINT64_C(20),
                        tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    fn_box b = make_box(std::move(t));
    return b.apply_box(UINT64_C(99));
  }();
  /// TEST 3: Two partial applications of same variable. Second one should not
  /// move t.
  static inline const uint64_t bug_double_partial = []() {
    return []() {
      tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                          UINT64_C(20),
                          tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
      crane::fn<uint64_t(uint64_t)> f =
          [=](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
      crane::fn<uint64_t(uint64_t)> g =
          [&](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
      return f(UINT64_C(1)) + g(UINT64_C(2));
    }();
  }();
  static inline const uint64_t bug_partial_then_id = []() {
    return []() {
      tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                          UINT64_C(20),
                          tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
      crane::fn<uint64_t(uint64_t)> f =
          [=](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
      tree t2 = t.tree_id();
      if (std::holds_alternative<tree::Leaf>(t2.v_mut())) {
        return f(UINT64_C(0));
      } else {
        auto &[_, v, _] = std::get<tree::Node>(t2.v_mut());
        return f(std::move(v));
      }
    }();
  }();
};
