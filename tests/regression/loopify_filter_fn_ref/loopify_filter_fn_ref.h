#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct LoopifyFilterFnRef {
  /// A binary tree with elements at nodes.
  template <typename A> struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree<A>> a0;
      A a1;
      std::shared_ptr<tree<A>> a2;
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

    static tree<A> leaf() { return tree<A>(Leaf{}); }

    static tree<A> node(crane::shared_child_slot<tree<A>> a0, A a1,
                        crane::shared_child_slot<tree<A>> a2) {
      return tree<A>(Node{a0.take(), std::move(a1), a2.take()});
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
      crane::small_vector<std::shared_ptr<tree<A>>> _stack = {};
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
  };

  template <typename A, typename P, typename F>
  static P tree_rect(P leaf, F &&node, const tree<A> &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree<A> *t;
    };

    struct _after_first_tree_rect {
      std::shared_ptr<tree<A>> t0;
      A a;
      const tree<A> *t1;
    };

    struct _after_second_tree_rect {
      std::shared_ptr<tree<A>> t0;
      A a;
      const tree<A> *t1;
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
        const tree<A> &t = *std::get<_call>(_popped).t;
        _stack.pop_back();
        if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
          _result = leaf;
        } else {
          const auto &[t0, a, t1] = std::get<typename tree<A>::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{t0, a, t1.get()});
          _stack.emplace_back(_call{t0.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
        const tree<A> &t1 = *std::get<_after_first_tree_rect>(_popped).t1;
        auto [t0, a, _] = std::move(std::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_second_tree_rect{std::move(t0), std::move(a),
                                                    &t1, std::move(_result)});
        _stack.emplace_back(_call{&t1});
      } else {
        const tree<A> &t1 = *std::get<_after_second_tree_rect>(_popped).t1;
        auto [t0, a, _, tree_rect_result] =
            std::move(std::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        _result =
            node(*t0, std::move(tree_rect_result), a, t1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree<A> &t) {
    return tree_rect<A, P>(std::move(leaf), node, t);
  }

  /// Recursive filter: takes a predicate @p f and recurses on both subtrees.
  /// When loopified, @p f is stored in continuation frame structs. If @p f is
  /// passed as a function reference (e.g. a named function), the template
  /// parameter `F0` deduces to a reference type, and the generated frame struct
  /// field `F0 f` becomes ill-formed with std::move.
  template <typename A, typename F>
  static tree<A> filter(F &&f, const tree<A> &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree<A> *t;
    };

    struct _after_first_filter {
      A x;
      const tree<A> *r;
    };

    struct _after_second_filter {
      A x;
      tree<A> filter_result;
    };

    using _frame =
        std::variant<_call, _after_first_filter, _after_second_filter>;
    tree<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const tree<A> &t = *std::get<_call>(_popped).t;
        _stack.pop_back();
        if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
          _result = tree<A>::leaf();
        } else {
          const auto &[l, x, r] = std::get<typename tree<A>::Node>(t.v());
          _stack.emplace_back(_after_first_filter{x, r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_filter>(_popped)) {
        const tree<A> &r = *std::get<_after_first_filter>(_popped).r;
        auto [x, _] = std::move(std::get<_after_first_filter>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_filter{std::move(x), std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else {
        auto [x, l_] = std::move(std::get<_after_second_filter>(_popped));
        _stack.pop_back();
        tree<A> r_ = std::move(_result);
        if (f(x)) {
          _result = tree<A>::node(std::move(l_), std::move(x), std::move(r_));
        } else {
          _result = std::move(l_);
        }
      }
    }
    return _result;
  }

  /// A concrete predicate — will be passed as a function reference.
  static bool is_positive(uint64_t n);
  /// Entry point that calls filter with a named function.
  static inline const tree<uint64_t> test_filter = filter<uint64_t>(
      is_positive,
      tree<uint64_t>::node(tree<uint64_t>::node(tree<uint64_t>::leaf(), 0,
                                                tree<uint64_t>::leaf()),
                           1, tree<uint64_t>::node(tree<uint64_t>::leaf(), 2,
                                                   tree<uint64_t>::leaf())));
};
