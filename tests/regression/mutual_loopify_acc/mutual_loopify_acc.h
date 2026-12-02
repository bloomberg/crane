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

struct MutualLoopifyAcc {
  struct tree;
  struct forest;

  struct tree {
    // TYPES
    struct Leaf {
      uint64_t a0;
    };

    struct Node {
      std::shared_ptr<forest> a0;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(std::move(_v)) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf(uint64_t a0) { return tree(Leaf{a0}); }

    static tree node(forest a0) {
      return tree(Node{std::make_shared<forest>(std::move(a0))});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<tree>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<forest>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<forest::Fcons>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
            }
          }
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
  };

  struct forest {
    // TYPES
    struct Fnil {};

    struct Fcons {
      std::shared_ptr<tree> a0;
      std::shared_ptr<forest> a1;
    };

    using variant_t = std::variant<Fnil, Fcons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    forest() {}

    explicit forest(Fnil _v) : v_(_v) {}

    explicit forest(Fcons _v) : v_(std::move(_v)) {}

    static forest fnil() { return forest(Fnil{}); }

    static forest fcons(tree a0, crane::shared_child_slot<forest> a1) {
      return forest(Fcons{std::make_shared<tree>(std::move(a0)), a1.take()});
    }

    // MANIPULATORS
    ~forest() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Fcons>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<forest>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<tree>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<tree::Node>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
              }
            }
          }
        }
      }
    }

    forest(const forest &) = default;
    forest &operator=(const forest &) = default;
    forest(forest &&) = default;
    forest &operator=(forest &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F0, typename F1>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
  static P tree_rect(F0 &&f, F1 &&f0, const tree &t) {
    if (std::holds_alternative<tree::Leaf>(t.v())) {
      const auto &[n] = std::get<tree::Leaf>(t.v());
      return f(n);
    } else {
      const auto &[f1] = std::get<tree::Node>(t.v());
      return f0(*f1);
    }
  }

  template <typename P, typename F0, typename F1>
  static P tree_rec(F0 &&f, F1 &&f0, const tree &t) {
    return tree_rect<P>(f, f0, t);
  }

  template <typename P, typename F1>
  static P forest_rect(P f, F1 &&f0, const forest &f1) {
    // Explicit stack for the non-tail recursion of forest_rect.
    struct _call {
      const forest *f1;
    };

    struct _after_forest_rect {
      std::shared_ptr<tree> t;
      std::shared_ptr<forest> f2;
    };

    using _frame = std::variant<_call, _after_forest_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&f1});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [f1_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const forest &f1 = *f1_ptr;
        if (std::holds_alternative<forest::Fnil>(f1.v())) {
          _result = f;
        } else {
          const auto &[t, f2] = std::get<forest::Fcons>(f1.v());
          _stack.emplace_back(_after_forest_rect{t, f2});
          _stack.emplace_back(_call{f2.get()});
        }
      } else {
        auto [t, f2] = std::move(std::get<_after_forest_rect>(_popped));
        _stack.pop_back();
        _result = f0(*t, *f2, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F1>
  static P forest_rec(P f, F1 &&f0, const forest &f1) {
    return forest_rect<P>(std::move(f), f0, f1);
  }

  static uint64_t tsum(uint64_t acc, const tree &t);
  static uint64_t fsum(uint64_t acc, const forest &f);
  static tree chain(uint64_t n, tree acc);
  static uint64_t go(uint64_t n);
};
