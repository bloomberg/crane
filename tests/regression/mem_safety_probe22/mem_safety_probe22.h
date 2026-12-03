#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct MemSafetyProbe22 {
  /// Probe 22: Owned-parameter loopification with continuation frames.
  ///
  /// Attack vector: When a recursive function takes a value-type tree by value
  /// (owned, not pointer-safe), the loopifier uses v_mut() for the match and
  /// optimize_frame_push_args can std::move children in _Enter frames. If
  /// continuation frames (_After) store raw pointers to OTHER children, those
  /// pointers dangle when the local tree goes out of scope at the end of the
  /// handler block.
  ///
  /// Key: the recursive call must take a DIFFERENT tree (not the original
  /// parameter) so the parameter is not pointer-safe.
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
  };

  template <typename P, typename F>
  static P tree_rect(P leaf, F &&node, const tree &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree *t;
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
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const tree &t = *std::get<_call>(_popped).t;
        _stack.pop_back();
        if (std::holds_alternative<tree::Leaf>(t.v())) {
          _result = leaf;
        } else {
          const auto &[t0, n, t1] = std::get<tree::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{t0, n, t1.get()});
          _stack.emplace_back(_call{t0.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
        const tree &t1 = *std::get<_after_first_tree_rect>(_popped).t1;
        auto [t0, n, _] = std::move(std::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_tree_rect{std::move(t0), n, &t1, std::move(_result)});
        _stack.emplace_back(_call{&t1});
      } else {
        const tree &t1 = *std::get<_after_second_tree_rect>(_popped).t1;
        auto [t0, n, _, tree_rect_result] =
            std::move(std::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        _result =
            node(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree &t) {
    return tree_rect<P>(std::move(leaf), node, t);
  }

  static uint64_t tree_sum(const tree &t);
  /// TEST 1: Two recursive calls on CHILDREN, but the function takes tree by
  /// value because it also returns/stores it.
  static std::pair<tree, uint64_t> sum_and_rebuild(const tree &t);
  static inline const uint64_t test_sum_and_rebuild =
      sum_and_rebuild(tree::node(tree::node(tree::leaf(), 1, tree::leaf()), 5,
                                 tree::node(tree::leaf(), 2,
                                            tree::leaf())))
          .second;
  /// TEST 2: Function that recurses on children AND stores result in
  /// constructor, forcing the tree to be owned.
  static tree double_tree(const tree &t);
  static inline const uint64_t test_double_tree = tree_sum(
      double_tree(tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 5,
                             tree::node(tree::leaf(), 7, tree::leaf()))));
  /// TEST 3: Two recursive calls with child + value in result.
  static uint64_t weighted_sum(const tree &t, uint64_t w);
  static inline const uint64_t test_weighted_sum =
      weighted_sum(tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 5,
                              tree::node(tree::leaf(), 7, tree::leaf())),
                   1);
  /// TEST 4: Function with constructed-tree recursive calls.
  static uint64_t split_sum(const tree &t, uint64_t n);
  static inline const uint64_t test_split_sum =
      split_sum(tree::node(tree::leaf(), 10, tree::leaf()), 1);

  /// TEST 5: Tree map with two recursive calls on children.
  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t &>
  static tree tree_map(F &&f, const tree &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree *t;
    };

    struct _after_first_tree_map {
      uint64_t v;
      const tree *r;
    };

    struct _after_second_tree_map {
      uint64_t v;
      tree tree_map_result;
    };

    using _frame =
        std::variant<_call, _after_first_tree_map, _after_second_tree_map>;
    tree _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const tree &t = *std::get<_call>(_popped).t;
        _stack.pop_back();
        if (std::holds_alternative<tree::Leaf>(t.v())) {
          _result = tree::leaf();
        } else {
          const auto &[l, v, r] = std::get<tree::Node>(t.v());
          _stack.emplace_back(_after_first_tree_map{v, r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_map>(_popped)) {
        const tree &r = *std::get<_after_first_tree_map>(_popped).r;
        auto [v, _] = std::move(std::get<_after_first_tree_map>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_second_tree_map{v, std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else {
        auto [v, tree_map_result] =
            std::move(std::get<_after_second_tree_map>(_popped));
        _stack.pop_back();
        _result =
            tree::node(std::move(tree_map_result), f(v), std::move(_result));
      }
    }
    return _result;
  }

  static inline const uint64_t test_tree_map = tree_sum(tree_map(
      [](uint64_t n) { return n + 10; },
      tree::node(tree::node(tree::leaf(), 1, tree::leaf()), 2,
                 tree::node(tree::leaf(), 3, tree::leaf()))));
  /// TEST 6: Mirror tree (swap children). Two recursive calls.
  static tree mirror(const tree &t);
  static inline const uint64_t test_mirror =
      tree_sum(tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 2,
                          tree::node(tree::leaf(), 1, tree::leaf())));
  /// TEST 7: Insert into BST (non-pointer-safe because constructed tree in
  /// recursive call).
  static tree insert(const tree &t, uint64_t x);
  static tree insert_all(tree t, const List<uint64_t> &xs);
  static inline const uint64_t test_insert =
      tree_sum(insert_all(tree::leaf(), List<uint64_t>::of({5, 3, 7, 1, 9})));
  /// TEST 8: Deep tree transformation with two recursive calls.
  static tree label_depth(const tree &t, uint64_t d);
  static inline const uint64_t test_label_depth = tree_sum(
      label_depth(tree::node(tree::node(tree::leaf(), 0, tree::leaf()), 0,
                             tree::node(tree::leaf(), 0, tree::leaf())),
                  1));
};
