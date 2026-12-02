#pragma once
/// @file
/// Crane bug: a loopified method whose function argument changes between
/// recursive calls does not compile. `go` becomes a method of `tree` (a second
/// inductive in the module makes it one), and methods are loopified. The method
/// takes its function as `template <typename F0> F0 &&f`, and the loop's frame
/// stores it as `std::decay_t<F0>`, a type that fits only the caller's own
/// lambda; the recursive call passes a new lambda, `fun y => f (y + x)`, which
/// does not convert to it. The free function version stores `crane::fn`, and so
/// does the method under `Crane NoLoopify`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct LoopifyMethodVaryingFnArg {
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

    uint64_t go(const crane::fn<uint64_t(uint64_t)> &f) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of go.
      struct _call {
        const tree *_self;
        crane::fn<uint64_t(uint64_t)> f;
      };

      struct _after_first_go {
        crane::fn<uint64_t(uint64_t)> f;
        const tree *r;
      };

      struct _after_second_go {
        uint64_t go_result;
      };

      using _frame = std::variant<_call, _after_first_go, _after_second_go>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, f});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, f] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = f(UINT64_C(0));
          } else {
            const auto &[l, x, r] = std::get<tree::Node>(_sv.v());
            const tree &l_value = *l;
            const tree &r_value = *r;
            _stack.emplace_back(_after_first_go{f, r.get()});
            _stack.emplace_back(
                _call{&l_value, [=](uint64_t y) { return f(y + x); }});
          }
        } else if (std::holds_alternative<_after_first_go>(_popped)) {
          auto [f, r_ptr] = std::move(std::get<_after_first_go>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          const tree &r_value = r;
          _stack.emplace_back(_after_second_go{_result});
          _stack.emplace_back(_call{&r_value, f});
        } else {
          auto [go_result] = std::move(std::get<_after_second_go>(_popped));
          _stack.pop_back();
          _result = go_result + _result;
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

  template <typename A> struct tagged {
    // DATA
    A x;

    // ACCESSORS
    tagged<A> clone() const { return {x}; }

    // CREATORS
    static tagged<A> tag(A x) { return {std::move(x)}; }

    template <typename T1, typename F0>
    T1 tagged_rec(F0 &&f, const A &_x) const {
      return this->template tagged_rect<T1>(f, _x);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const A &>
    T1 tagged_rect(F0 &&f, const A &) const {
      const auto &[x] = *this;
      return f(x);
    }
  };

  static inline const uint64_t result =
      tree::node(tree::node(tree::leaf(), UINT64_C(1), tree::leaf()),
                 UINT64_C(2), tree::leaf())
          .go([](uint64_t x) { return x + 1; });
};
