#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct ThisCaptureDangling {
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

    /// BUG HYPOTHESIS: When ThisCaptureDangling::get_fn is methodified (tree is
    /// the only inductive), the first argument `t` becomes the raw `this`
    /// pointer.
    ///
    /// The return type is `option (nat -> nat)` — one branch returns `None`,
    /// the other returns `Some (fun x => x + tree_sum t)`. The `option` wrapper
    /// prevents lambda flattening, so the inner lambda IS a genuine C++ lambda.
    ///
    /// The lambda captures `this` via `=, this`. Since the return type does NOT
    /// contain `shared_ptr<tree>`, `replace_return_this_stmt` is NOT applied —
    /// `this` stays as a raw pointer. If the closure outlives the tree's
    /// `shared_ptr`, we have use-after-free.
    ///
    /// Note: `option` is custom-extracted to `std::optional`.
    std::optional<crane::fn<uint64_t(uint64_t)>> get_fn() const {
      tree _self_val = *this;
      auto _cs = this->tree_sum();
      if (_cs == 0) {
        return std::optional<crane::fn<uint64_t(uint64_t)>>();
      }
      return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>([=, _self_val = std::move(_self_val)](
              uint64_t x) { return x + _self_val.tree_sum(); }));
    }

    uint64_t tree_sum() const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tree_sum.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_sum {
        uint64_t v;
        const tree *r;
      };

      struct _after_second_tree_sum {
        uint64_t v;
        uint64_t tree_sum_result;
      };

      using _frame =
          std::variant<_call, _after_first_tree_sum, _after_second_tree_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[l, v, r] = std::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_tree_sum{v, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_sum>(_popped)) {
          auto [v, r_ptr] = std::move(std::get<_after_first_tree_sum>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_tree_sum{v, _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [v, tree_sum_result] =
              std::move(std::get<_after_second_tree_sum>(_popped));
          _stack.pop_back();
          _result = tree_sum_result + v + _result;
        }
      }
      return _result;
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

  struct wrapper {
    // DATA
    tree a0;

    // ACCESSORS
    wrapper clone() const { return {a0}; }

    // CREATORS
    static wrapper wrap(tree a0) { return {std::move(a0)}; }
  };

  template <typename P, typename F0>
    requires std::is_invocable_r_v<P, F0 &, const tree &>
  static P wrapper_rect(F0 &&f, const wrapper &w) {
    const auto &[t] = w;
    return f(t);
  }

  template <typename P, typename F0>
  static P wrapper_rec(F0 &&f, const wrapper &w) {
    return wrapper_rect<P>(f, w);
  }

  /// test1: Call ThisCaptureDangling::get_fn on a temporary tree with sum=42.
  /// The tree shared_ptr is released after ThisCaptureDangling::get_fn returns.
  /// Unwrapping the option and calling the closure dereferences the dangling
  /// `this`. Expected: match result is Some f, then f 10 = 10 + 42 = 52.
  static inline const uint64_t test1 = []() -> uint64_t {
    auto _cs = tree::node(tree::leaf(), UINT64_C(42), tree::leaf()).get_fn();
    if (_cs.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *_cs;
      return f(UINT64_C(10));
    } else {
      return 999;
    }
  }();
  /// test2: Same pattern with a larger tree (sum = 42). Expected: 5 + 42 = 47.
  static inline const uint64_t test2 = []() -> uint64_t {
    auto _cs =
        tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                   UINT64_C(20),
                   tree::node(tree::leaf(), UINT64_C(12),
                              tree::leaf()))
            .get_fn();
    if (_cs.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *_cs;
      return f(UINT64_C(5));
    } else {
      return 999;
    }
  }();
  /// test3: Allocate another tree between getting the closure and calling it.
  /// This increases memory pressure on the freed region. Expected: f noise =
  /// noise + 100 where noise = 1+2+3 = 6. So 106.
  static inline const uint64_t test3 = []() {
    std::optional<crane::fn<uint64_t(uint64_t)>> opt =
        tree::node(tree::leaf(), UINT64_C(100), tree::leaf()).get_fn();
    uint64_t noise =
        tree::node(tree::node(tree::leaf(), UINT64_C(1), tree::leaf()),
                   UINT64_C(2),
                   tree::node(tree::leaf(), UINT64_C(3),
                              tree::leaf()))
            .tree_sum();
    if (opt.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *opt;
      return f(noise);
    } else {
      return UINT64_C(999);
    }
  }();
};
