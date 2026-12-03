#pragma once
/// @file
/// A recursive call that ends a branch of a match standing as an operand.
///
/// Normalize binds such a match to a temporary, and translation runs a bound
/// match that is neither custom nor a record's in a lambda invoked in place, or
/// as a conditional expression: the calls its branches end in are ordinary
/// calls there, which no loop takes as turns. ControlIR took them for points
/// the machine resumes at, so `depthish` was entered by no call and `mirror`
/// left calls its ControlIR said it took; both were declined, which
/// `CRANE_CHECK_IR` reports of a loop the plan commits to. Normalize now copies
/// what follows such a match into its branches, so the calls are turns and both
/// functions are machines, on trees of any depth.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct LoopifyOperandMatchCall {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree> l;
      std::shared_ptr<tree> r;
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

    static tree node(crane::shared_child_slot<tree> l,
                     crane::shared_child_slot<tree> r) {
      return tree(Node{l.take(), r.take()});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->l && _alt->l.use_count() == 1) ||
              (_alt->r && _alt->r.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            _stack.push_back(std::move(_alt->l));
          }
          if (_alt->r && _alt->r.use_count() == 1) {
            _stack.push_back(std::move(_alt->r));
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
  };

  template <typename P, typename F>
  static P tree_rect(P leaf, F &&node, const tree &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree *t;
    };

    struct _after_first_tree_rect {
      std::shared_ptr<tree> l;
      const tree *r;
    };

    struct _after_second_tree_rect {
      std::shared_ptr<tree> l;
      const tree *r;
      P tree_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_tree_rect, _after_second_tree_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const tree &t = *std::get<_call>(_popped).t;
        _stack.pop_back();
        if (std::holds_alternative<tree::Leaf>(t.v())) {
          _result = leaf;
        } else {
          const auto &[l, r] = std::get<tree::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{l, r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
        const tree &r = *std::get<_after_first_tree_rect>(_popped).r;
        auto [l, _] = std::move(std::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_tree_rect{std::move(l), &r, std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else {
        const tree &r = *std::get<_after_second_tree_rect>(_popped).r;
        auto [l, _, tree_rect_result] =
            std::move(std::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        _result = node(*l, std::move(tree_rect_result), r, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree &t) {
    return tree_rect<P>(std::move(leaf), node, t);
  }

  static uint64_t depthish(const tree &t);
  static tree mirror(const tree &t);
  static uint64_t size(const tree &t);
  static tree comb(uint64_t n);
};
