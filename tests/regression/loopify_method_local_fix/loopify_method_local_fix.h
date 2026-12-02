#pragma once
/// @file
/// A local fixpoint in a function generated as a method of its inductive.
///
/// Loopify lowers the local fixpoints in the body of every function it
/// transforms, after the function's own loop, but it lowered a method's own
/// recursion only: `drain`, a method of `tree`, counted down through a lambda
/// calling itself, one C++ stack frame per step.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct LoopifyMethodLocalFix {
  struct Tree {
    struct tree {
      // TYPES
      struct Leaf {};

      struct Node {
        std::shared_ptr<tree> a0;
        uint64_t a1;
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

      static tree node(crane::shared_child_slot<tree> a0, uint64_t a1) {
        return tree(Node{a0.take(), a1});
      }

      // MANIPULATORS
      ~tree() {
        // Release the children this node alone owns in a loop, not recursively,
        // so a deep value cannot overflow the stack.
        auto _next = [&](variant_t &_v) -> std::shared_ptr<tree> {
          if (auto *_alt = std::get_if<Node>(&_v)) {
            if (_alt->a0 && _alt->a0.use_count() == 1) {
              std::atomic_thread_fence(std::memory_order_acquire);
              return std::move(_alt->a0);
            }
          }
          return nullptr;
        };
        std::shared_ptr<tree> _cur = _next(v_mut());
        while (_cur) {
          _cur = _next(_cur->v_mut());
        }
      }

      tree(const tree &) = default;
      tree &operator=(const tree &) = default;
      tree(tree &&) = default;
      tree &operator=(tree &&) = default;

      inline variant_t &v_mut() { return v_; }

      // ACCESSORS
      const variant_t &v() const { return v_; }

      template <typename P, typename F1> P tree_rect(P f, F1 &&f0) const {
        const tree *_self = this;

        // Explicit stack for the non-tail recursion of tree_rect.
        struct _call {
          const tree *_self;
        };

        struct _after_tree_rect {
          std::shared_ptr<tree> t0;
          uint64_t n;
        };

        using _frame = std::variant<_call, _after_tree_rect>;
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
              const auto &[t0, n] = std::get<tree::Node>(_sv.v());
              _stack.emplace_back(_after_tree_rect{t0, n});
              _stack.emplace_back(_call{t0.get()});
            }
          } else {
            auto [t0, n] = std::move(std::get<_after_tree_rect>(_popped));
            _stack.pop_back();
            _result = f0(*t0, std::move(_result), n);
          }
        }
        return _result;
      }

      template <typename P, typename F1> P tree_rec(P f, F1 &&f0) const {
        return this->template tree_rect<P>(std::move(f), f0);
      }

      uint64_t drain(uint64_t n) const {
        // Tail recursion as a loop.
        const tree *cur = this;
        while (true) {
          auto &&_sv = *cur;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            uint64_t acc = 0;
            // Tail recursion as a loop.
            uint64_t cur_acc = acc;
            uint64_t cur_k = n;
            while (cur_k != 0) {
              ++cur_acc;
              --cur_k;
            }
            return cur_acc;
          } else {
            const auto &[l, m] = std::get<tree::Node>(_sv.v());
            cur = l.get();
            n = n + m;
          }
        }
      }
    };
  };
};
