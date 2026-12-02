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
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        return 0;
      } else {
        const auto &[l, v, r] = std::get<tree::Node>(this->v());
        const tree &l_value = *l;
        const tree &r_value = *r;
        if (std::holds_alternative<tree::Leaf>(l_value.v())) {
          return r_value.tree_sum() + v;
        } else {
          const auto &[ll, lv, lr] = std::get<tree::Node>(l_value.v());
          const tree &ll_value = *ll;
          const tree &lr_value = *lr;
          crane::fn<uint64_t(uint64_t)> f =
              [=, lr_value = lr_value, r_value = r_value](uint64_t n) {
                return r_value.tree_sum() + lr_value.tree_sum() + n;
              };
          return f(lv) + ll_value.tree_sum();
        }
      }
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
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<typename mylist<A>::Mynil>(_sv.v())) {
          auto _value = std::move(l2);
          (_write ? *(*_write = std::make_shared<mylist<A>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[x, xs] = std::get<typename mylist<A>::Mycons>(_sv.v());
          auto _cell = typename mylist<A>::Mycons(x, nullptr);
          mylist<A> &_node = _write ? *(*_write = std::make_shared<mylist<A>>(
                                            std::move(_cell)))
                                    : _root.emplace(std::move(_cell));
          _write = &std::get<typename mylist<A>::Mycons>(_node.v_mut()).a1;
          cur = xs.get();
          continue;
        }
      }
      return std::move(*_root);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const A &>
    mylist<T1> map_list(F0 &&f) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<mylist<T1>> _root{};
      std::shared_ptr<mylist<T1>> *_write = nullptr;
      const mylist<A> *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<typename mylist<A>::Mynil>(_sv.v())) {
          auto _value = mylist<T1>::mynil();
          (_write ? *(*_write = std::make_shared<mylist<T1>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[x, xs] = std::get<typename mylist<A>::Mycons>(_sv.v());
          auto _cell = typename mylist<T1>::Mycons(f(x), nullptr);
          mylist<T1> &_node = _write ? *(*_write = std::make_shared<mylist<T1>>(
                                             std::move(_cell)))
                                     : _root.emplace(std::move(_cell));
          _write = &std::get<typename mylist<T1>::Mycons>(_node.v_mut()).a1;
          cur = xs.get();
          continue;
        }
      }
      return std::move(*_root);
    }

    uint64_t length() const {
      // Loop replaces the recursion; _pending counts the calls still to finish.
      std::size_t _pending = 0;
      const mylist<A> *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<typename mylist<A>::Mynil>(_sv.v())) {
          uint64_t _result = 0;
          while (_pending != 0) {
            ++_result;
            --_pending;
          }
          return _result;
        } else {
          const auto &[_, xs] = std::get<typename mylist<A>::Mycons>(_sv.v());
          ++_pending;
          cur = xs.get();
        }
      }
    }

    template <typename T1, typename F1> T1 mylist_rec(T1 f, F1 &&f0) const {
      return this->template mylist_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 mylist_rect(T1 f, F1 &&f0) const {
      const mylist<A> *_self = this;

      // Explicit stack for the non-tail recursion of mylist_rect.
      struct _call {
        const mylist<A> *_self;
      };

      struct _after_mylist_rect {
        A y;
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
          auto &&_sv = *_self;
          if (std::holds_alternative<typename mylist<A>::Mynil>(_sv.v())) {
            _result = f;
          } else {
            const auto &[y, m0] = std::get<typename mylist<A>::Mycons>(_sv.v());
            _stack.emplace_back(_after_mylist_rect{y, m0});
            _stack.emplace_back(_call{m0.get()});
          }
        } else {
          auto [y, m0] = std::move(std::get<_after_mylist_rect>(_popped));
          _stack.pop_back();
          _result = f0(y, *m0, std::move(_result));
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
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(3), tree::leaf()),
                        UINT64_C(7),
                        tree::node(tree::leaf(), UINT64_C(11), tree::leaf()));
    auto [vals, fns] = tree_vals_and_fns(t);
    uint64_t val_sum = sum_list(vals);
    uint64_t fn_sum = sum_list(fns.template map_list<uint64_t>(
        [](const crane::fn<uint64_t(uint64_t)> &f) { return f(UINT64_C(0)); }));
    return val_sum + fn_sum;
  }();
  static inline const uint64_t test_double_match = []() {
    tree t = tree::node(
        tree::node(tree::node(tree::leaf(), UINT64_C(1), tree::leaf()),
                   UINT64_C(2),
                   tree::node(tree::leaf(), UINT64_C(3), tree::leaf())),
        UINT64_C(10), tree::node(tree::leaf(), UINT64_C(20), tree::leaf()));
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

      // Explicit stack for the non-tail recursion of eval_ftree.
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
          auto &&_sv = *_self;
          if (std::holds_alternative<ftree::FLeaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[l, f, r] = std::get<ftree::FNode>(_sv.v());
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

    template <typename P, typename F1> P ftree_rec(P f, F1 &&f0) const {
      return this->template ftree_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P ftree_rect(P f, F1 &&f0) const {
      const ftree *_self = this;

      // Explicit stack for the non-tail recursion of ftree_rect.
      struct _call {
        const ftree *_self;
      };

      struct _after_first_ftree_rect {
        std::shared_ptr<ftree> f2;
        crane::fn<uint64_t(uint64_t)> n;
        const ftree *f3;
      };

      struct _after_second_ftree_rect {
        std::shared_ptr<ftree> f2;
        crane::fn<uint64_t(uint64_t)> n;
        const ftree *f3;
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
          auto &&_sv = *_self;
          if (std::holds_alternative<ftree::FLeaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[f2, n, f3] = std::get<ftree::FNode>(_sv.v());
            _stack.emplace_back(_after_first_ftree_rect{f2, n, f3.get()});
            _stack.emplace_back(_call{f2.get()});
          }
        } else if (std::holds_alternative<_after_first_ftree_rect>(_popped)) {
          auto [f2, n, f3_ptr] =
              std::move(std::get<_after_first_ftree_rect>(_popped));
          _stack.pop_back();
          const ftree &f3 = *f3_ptr;
          _stack.emplace_back(_after_second_ftree_rect{
              std::move(f2), std::move(n), &f3, std::move(_result)});
          _stack.emplace_back(_call{f3_ptr});
        } else {
          auto [f2, n, f3_ptr, ftree_rect_result] =
              std::move(std::get<_after_second_ftree_rect>(_popped));
          _stack.pop_back();
          const ftree &f3 = *f3_ptr;
          _result =
              f0(*f2, std::move(ftree_rect_result), n, f3, std::move(_result));
        }
      }
      return _result;
    }
  };

  static ftree tree_to_ftree(const tree &t);
  static inline const uint64_t test_ftree = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(3), tree::leaf()),
                        UINT64_C(7),
                        tree::node(tree::leaf(), UINT64_C(11), tree::leaf()));
    ftree ft = tree_to_ftree(t);
    return ft.eval_ftree(UINT64_C(100));
  }();
  /// TEST 6: Flatten a tree of lists into a single list, where each list
  /// element is a closure.
  static mylist<crane::fn<uint64_t(uint64_t)>> flatten_tree_fns(const tree &t);
  static inline const uint64_t test_flatten_fns = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(3), tree::leaf()),
                        UINT64_C(7),
                        tree::node(tree::leaf(), UINT64_C(11), tree::leaf()));
    mylist<crane::fn<uint64_t(uint64_t)>> fns = flatten_tree_fns(t);
    return sum_list(fns.template map_list<uint64_t>(
        [](const crane::fn<uint64_t(uint64_t)> &f) { return f(UINT64_C(1)); }));
  }();
};
