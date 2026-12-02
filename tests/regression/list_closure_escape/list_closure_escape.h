#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct ListClosureEscape {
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

  /// A simple list of closures.
  struct fn_list {
    // TYPES
    struct FNil {};

    struct FCons {
      crane::fn<uint64_t(uint64_t)> a0;
      std::shared_ptr<fn_list> a1;
    };

    using variant_t = std::variant<FNil, FCons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    fn_list() {}

    explicit fn_list(FNil _v) : v_(_v) {}

    explicit fn_list(FCons _v) : v_(std::move(_v)) {}

    static fn_list fnil() { return fn_list(FNil{}); }

    static fn_list fcons(crane::fn<uint64_t(uint64_t)> a0,
                         crane::shared_child_slot<fn_list> a1) {
      return fn_list(FCons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~fn_list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<fn_list> {
        if (auto *_alt = std::get_if<FCons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<fn_list> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    fn_list(const fn_list &) = default;
    fn_list &operator=(const fn_list &) = default;
    fn_list(fn_list &&) = default;
    fn_list &operator=(fn_list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t apply_first(uint64_t x) const {
      if (std::holds_alternative<fn_list::FNil>(this->v())) {
        return x;
      } else {
        const auto &[f, _] = std::get<fn_list::FCons>(this->v());
        return f(x);
      }
    }

    template <typename P, typename F1> P fn_list_rec(P f, F1 &&f0) const {
      return this->template fn_list_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P fn_list_rect(P f, F1 &&f0) const {
      const fn_list *_self = this;

      // Explicit stack for the non-tail recursion of fn_list_rect.
      struct _call {
        const fn_list *_self;
      };

      struct _after_fn_list_rect {
        crane::fn<uint64_t(uint64_t)> n;
        std::shared_ptr<fn_list> f2;
      };

      using _frame = std::variant<_call, _after_fn_list_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<fn_list::FNil>(_sv.v())) {
            _result = f;
          } else {
            const auto &[n, f2] = std::get<fn_list::FCons>(_sv.v());
            _stack.emplace_back(_after_fn_list_rect{n, f2});
            _stack.emplace_back(_call{f2.get()});
          }
        } else {
          auto [n, f2] = std::move(std::get<_after_fn_list_rect>(_popped));
          _stack.pop_back();
          _result = f0(n, *f2, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// BUG: partial applications stored in a custom list via FCons. Each lambda
  /// for (sum_values t_i) captures t_i by `&`. When build_fns returns, t1 and
  /// t2 are destroyed.
  static fn_list build_fns(tree t1, tree t2);
  static inline const uint64_t bug_list_clobber = []() {
    tree t1 = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                         UINT64_C(20),
                         tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    tree t2 = tree::node(tree::node(tree::leaf(), UINT64_C(77), tree::leaf()),
                         UINT64_C(88),
                         tree::node(tree::leaf(), UINT64_C(99), tree::leaf()));
    fn_list fns = build_fns(std::move(t1), std::move(t2));
    return fns.apply_first(UINT64_C(0));
  }();
};
