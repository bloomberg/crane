#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct MemSafetyProbe13 {
  /// Probe 13: Value-type move semantics and the flatten optimization.
  ///
  /// The flatten optimization (make_owned_param_matches +
  /// optimize_frame_push_args) marks match branches as owned and moves
  /// unique_ptr child fields into Enter frames. If a closure or continuation
  /// simultaneously references the same field, the move creates use-after-move.
  ///
  /// Also tests: closures returned from functions that take value-type
  /// parameters, and deep pattern match nesting with closures at each level.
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

    /// TEST 3: Function that matches twice on same tree. First match extracts
    /// subtrees, second match on a subtree creates a closure capturing the
    /// other subtree.
    uint64_t double_match() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return 0;
      }
      const auto &[l, v, r] = std::get<Node>(this->v());
      const tree &r_value = *r;
      if (std::holds_alternative<Leaf>(l->v())) {
        return r_value.tree_sum() + v;
      }
      const auto &[ll, lv, lr] = std::get<Node>(l->v());
      const tree &lr_value = *lr;
      crane::fn<uint64_t(uint64_t)> f =
          [=, lr_value = lr_value, r_value = r_value](uint64_t n) {
            return r_value.tree_sum() + lr_value.tree_sum() + n;
          };
      return f(lv) + ll->tree_sum();
    }

    uint64_t tree_sum() const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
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
          if (std::holds_alternative<Leaf>(_self->v())) {
            _result = 0;
          } else {
            const auto &[l, v, r] = std::get<Node>(_self->v());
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

    template <typename P, typename F> P tree_rec(P leaf, F &&node) const {
      return this->template tree_rect<P>(std::move(leaf), node);
    }

    template <typename P, typename F> P tree_rect(P leaf, F &&node) const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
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
          if (std::holds_alternative<Leaf>(_self->v())) {
            _result = leaf;
          } else {
            const auto &[t0, n, t1] = std::get<Node>(_self->v());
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
  };

  template <typename A> struct mylist {
    // TYPES
    struct Mynil {};

    struct Mycons {
      A a0;
      std::shared_ptr<mylist<A>> a1;
    };

    using variant_t = std::variant<Mynil, Mycons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mylist() {}

    explicit mylist(Mynil _v) : v_(_v) {}

    explicit mylist(Mycons _v) : v_(std::move(_v)) {}

    static mylist<A> mynil() { return mylist<A>(Mynil{}); }

    static mylist<A> mycons(A a0, crane::shared_child_slot<mylist<A>> a1) {
      return mylist<A>(Mycons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~mylist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<mylist<A>> {
        if (auto *_alt = std::get_if<Mycons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<mylist<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    mylist(const mylist &) = default;
    mylist &operator=(const mylist &) = default;
    mylist(mylist &&) = default;
    mylist &operator=(mylist &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    mylist<A> app(mylist<A> l2) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<mylist<A>> _root{};
      std::shared_ptr<mylist<A>> *_write = nullptr;
      const mylist<A> *cur = this;
      while (const auto *m = std::get_if<Mycons>(&cur->v())) {
        const auto &[x, xs] = *m;
        auto _cell = Mycons(x, nullptr);
        mylist<A> &_node =
            _write ? *(*_write = std::make_shared<mylist<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Mycons>(_node.v_mut()).a1;
        cur = xs.get();
      }
      auto _value = std::move(l2);
      (_write ? *(*_write = std::make_shared<mylist<A>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    mylist<T1> map_list(F &&f) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<mylist<T1>> _root{};
      std::shared_ptr<mylist<T1>> *_write = nullptr;
      const mylist<A> *cur = this;
      while (const auto *m = std::get_if<Mycons>(&cur->v())) {
        const auto &[x, xs] = *m;
        auto _cell = typename mylist<T1>::Mycons(f(x), nullptr);
        mylist<T1> &_node =
            _write ? *(*_write = std::make_shared<mylist<T1>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename mylist<T1>::Mycons>(_node.v_mut()).a1;
        cur = xs.get();
      }
      auto _value = mylist<T1>::mynil();
      (_write ? *(*_write = std::make_shared<mylist<T1>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    uint64_t length() const {
      std::size_t _pending = 0;
      const mylist<A> *cur = this;
      while (const auto *m = std::get_if<Mycons>(&cur->v())) {
        const auto &[_, xs] = *m;
        ++_pending;
        cur = xs.get();
      }
      return _pending;
    }

    template <typename T1, typename F>
    T1 mylist_rec(T1 mynil0, F &&mycons0) const {
      return this->template mylist_rect<T1>(std::move(mynil0), mycons0);
    }

    template <typename T1, typename F>
    T1 mylist_rect(T1 mynil0, F &&mycons0) const {
      const mylist<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const mylist<A> *_self;
      };

      struct _after_mylist_rect {
        A a;
        std::shared_ptr<mylist<A>> m0;
      };

      using _frame = std::variant<_call, _after_mylist_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Mynil>(_self->v())) {
            _result = mynil0;
          } else {
            const auto &[a, m0] = std::get<Mycons>(_self->v());
            _stack.emplace_back(_after_mylist_rect{a, m0});
            _stack.emplace_back(_call{m0.get()});
          }
        } else {
          auto [a, m0] = std::move(std::get<_after_mylist_rect>(_popped));
          _stack.pop_back();
          _result = mycons0(a, *m0, std::move(_result));
        }
      }
      return _result;
    }
  };

  static uint64_t sum_list(const mylist<uint64_t> &l);
  /// TEST 1: Double-recursion on tree where both subtrees are used in closures
  /// AND in recursive calls. Tests if the flatten optimization moves unique_ptr
  /// fields that are also captured by closures.
  static std::pair<mylist<uint64_t>, mylist<crane::fn<uint64_t(uint64_t)>>>
  tree_vals_and_fns(const tree &t);
  static inline const uint64_t test_vals_and_fns = []() {
    tree t = tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                        tree::node(tree::leaf(), 11, tree::leaf()));
    auto [vals, fns] = tree_vals_and_fns(t);
    uint64_t val_sum = sum_list(vals);
    uint64_t fn_sum = sum_list(fns.template map_list<uint64_t>(
        [](const crane::fn<uint64_t(uint64_t)> &f) { return f(UINT64_C(0)); }));
    return val_sum + fn_sum;
  }();
  static inline const uint64_t test_double_match = []() {
    tree t = tree::node(tree::node(tree::node(tree::leaf(), 1, tree::leaf()), 2,
                                   tree::node(tree::leaf(), 3, tree::leaf())),
                        10, tree::node(tree::leaf(), 20, tree::leaf()));
    return t.double_match();
  }();
  /// TEST 4: Deeply nested tree with closures at EVERY level. Each closure
  /// captures values from its level AND from the parent. Tests stack depth and
  /// closure lifetime with deep nesting.
  static tree make_deep(uint64_t n);
  static mylist<crane::fn<uint64_t(uint64_t)>> depth_fns(const tree &t,
                                                         uint64_t parent_val);
  static inline const uint64_t test_depth_fns = []() {
    tree t = make_deep(5);
    mylist<crane::fn<uint64_t(uint64_t)>> fns = depth_fns(t, 0);
    return sum_list(fns.template map_list<uint64_t>(
        [](const crane::fn<uint64_t(uint64_t)> &f) { return f(UINT64_C(0)); }));
  }();

  /// TEST 5: Transform a tree by replacing each value with a function, then
  /// evaluate. Tests closures in recursive tree transformation.
  struct ftree {
    // TYPES
    struct FLeaf {};

    struct FNode {
      std::shared_ptr<ftree> a0;
      crane::fn<uint64_t(uint64_t)> a1;
      std::shared_ptr<ftree> a2;
    };

    using variant_t = std::variant<FLeaf, FNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ftree() {}

    explicit ftree(FLeaf _v) : v_(_v) {}

    explicit ftree(FNode _v) : v_(std::move(_v)) {}

    static ftree fleaf() { return ftree(FLeaf{}); }

    static ftree fnode(crane::shared_child_slot<ftree> a0,
                       crane::fn<uint64_t(uint64_t)> a1,
                       crane::shared_child_slot<ftree> a2) {
      return ftree(FNode{a0.take(), std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~ftree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<FLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<FNode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ftree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<FNode>(&_v)) {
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

    ftree(const ftree &) = default;
    ftree &operator=(const ftree &) = default;
    ftree(ftree &&) = default;
    ftree &operator=(ftree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t eval_ftree(uint64_t base) const {
      const ftree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ftree *_self;
      };

      struct _after_first_eval_ftree {
        crane::fn<uint64_t(uint64_t)> f;
        const ftree *r;
      };

      struct _after_second_eval_ftree {
        crane::fn<uint64_t(uint64_t)> f;
        uint64_t eval_ftree_result;
      };

      using _frame = std::variant<_call, _after_first_eval_ftree,
                                  _after_second_eval_ftree>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<FLeaf>(_self->v())) {
            _result = 0;
          } else {
            const auto &[l, f, r] = std::get<FNode>(_self->v());
            _stack.emplace_back(_after_first_eval_ftree{f, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_eval_ftree>(_popped)) {
          auto [f, r_ptr] =
              std::move(std::get<_after_first_eval_ftree>(_popped));
          _stack.pop_back();
          const ftree &r = *r_ptr;
          _stack.emplace_back(_after_second_eval_ftree{std::move(f), _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [f, eval_ftree_result] =
              std::move(std::get<_after_second_eval_ftree>(_popped));
          _stack.pop_back();
          _result = eval_ftree_result + f(base) + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F> P ftree_rec(P fLeaf, F &&fNode) const {
      return this->template ftree_rect<P>(std::move(fLeaf), fNode);
    }

    template <typename P, typename F> P ftree_rect(P fLeaf, F &&fNode) const {
      const ftree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ftree *_self;
      };

      struct _after_first_ftree_rect {
        std::shared_ptr<ftree> f0;
        crane::fn<uint64_t(uint64_t)> n;
        const ftree *f1;
      };

      struct _after_second_ftree_rect {
        std::shared_ptr<ftree> f0;
        crane::fn<uint64_t(uint64_t)> n;
        const ftree *f1;
        P ftree_rect_result;
      };

      using _frame = std::variant<_call, _after_first_ftree_rect,
                                  _after_second_ftree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<FLeaf>(_self->v())) {
            _result = fLeaf;
          } else {
            const auto &[f0, n, f1] = std::get<FNode>(_self->v());
            _stack.emplace_back(_after_first_ftree_rect{f0, n, f1.get()});
            _stack.emplace_back(_call{f0.get()});
          }
        } else if (std::holds_alternative<_after_first_ftree_rect>(_popped)) {
          auto [f0, n, f1_ptr] =
              std::move(std::get<_after_first_ftree_rect>(_popped));
          _stack.pop_back();
          const ftree &f1 = *f1_ptr;
          _stack.emplace_back(_after_second_ftree_rect{
              std::move(f0), std::move(n), &f1, std::move(_result)});
          _stack.emplace_back(_call{f1_ptr});
        } else {
          const ftree &f1 = *std::get<_after_second_ftree_rect>(_popped).f1;
          auto [f0, n, _, ftree_rect_result] =
              std::move(std::get<_after_second_ftree_rect>(_popped));
          _stack.pop_back();
          _result = fNode(*f0, std::move(ftree_rect_result), n, f1,
                          std::move(_result));
        }
      }
      return _result;
    }
  };

  static ftree tree_to_ftree(const tree &t);
  static inline const uint64_t test_ftree = []() {
    tree t = tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                        tree::node(tree::leaf(), 11, tree::leaf()));
    ftree ft = tree_to_ftree(t);
    return ft.eval_ftree(100);
  }();
  /// TEST 6: Flatten a tree of lists into a single list, where each list
  /// element is a closure.
  static mylist<crane::fn<uint64_t(uint64_t)>> flatten_tree_fns(const tree &t);
  static inline const uint64_t test_flatten_fns = []() {
    tree t = tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                        tree::node(tree::leaf(), 11, tree::leaf()));
    mylist<crane::fn<uint64_t(uint64_t)>> fns = flatten_tree_fns(t);
    return sum_list(fns.template map_list<uint64_t>(
        [](const crane::fn<uint64_t(uint64_t)> &f) { return f(UINT64_C(1)); }));
  }();
};
