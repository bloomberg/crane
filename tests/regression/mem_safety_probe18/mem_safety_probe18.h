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

struct MemSafetyProbe18 {
  /// Probe 18: Complex ownership handoff patterns.
  ///
  /// Attack vectors:
  /// 1. Functions where the SAME argument appears in multiple positions of a
  /// single constructor call (potential double-move)
  /// 2. let-binding a function of a value, then using the value AGAIN
  /// (ownership tracking across let-bindings)
  /// 3. Passing a closure to a higher-order function that calls it multiple
  /// times (std::function copy semantics)
  /// 4. Complex constructor nesting where tree values appear at multiple levels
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

    /// TEST 9: Triple-use of a tree: compute sum, build a new tree, compute sum
    /// again
    uint64_t triple_use() const {
      uint64_t s1 = this->tree_sum();
      tree t2 =
          tree::node(crane::shared_child(this), s1, crane::shared_child(this));
      uint64_t s2 = t2.tree_sum();
      return s1 + s2;
    }

    /// TEST 7: Use a value type in a chain of let-bindings where each binding
    /// transforms the tree.
    uint64_t chain_transforms() const {
      tree t3 = tree::node(
          tree::node(
              tree::leaf(), UINT64_C(0),
              tree::node(crane::shared_child(this), UINT64_C(0), tree::leaf())),
          UINT64_C(0), crane::shared_child(this));
      return t3.tree_sum();
    }

    /// TEST 4: Build a tree from a tree, using it at multiple levels.
    tree tree_from_tree() const {
      return tree::node(
          tree::node(crane::shared_child(this), UINT64_C(0), tree::leaf()),
          this->tree_sum(),
          tree::node(tree::leaf(), UINT64_C(0), crane::shared_child(this)));
    }

    /// TEST 2: Let-bind tree_sum, then use the tree again. The tree should NOT
    /// be consumed by tree_sum.
    uint64_t let_reuse() const {
      uint64_t s = this->tree_sum();
      return s + this->tree_sum();
    }

    /// TEST 1: Same tree used in TWO different positions of a single
    /// constructor. Tests whether the tree is properly cloned.
    tree dup_tree() const {
      return tree::node(crane::shared_child(this), UINT64_C(0),
                        crane::shared_child(this));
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

    mylist<A> myapp(mylist<A> l2) const {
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
  static inline const uint64_t test_dup = []() {
    tree t = tree::node(tree::leaf(), UINT64_C(42), tree::leaf());
    return t.dup_tree().tree_sum();
  }();
  static inline const uint64_t test_let_reuse =
      tree::node(tree::node(tree::leaf(), UINT64_C(5), tree::leaf()),
                 UINT64_C(10),
                 tree::node(tree::leaf(), UINT64_C(15),
                            tree::leaf()))
          .let_reuse();

  /// TEST 3: Apply a higher-order function multiple times to a closure that
  /// captures a tree.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t> &&
             std::is_invocable_r_v<uint64_t, F0 &, uint64_t &>
  static uint64_t apply_twice(F0 &&f, uint64_t x) {
    return f(f(x));
  }

  static inline const uint64_t test_apply_twice = []() {
    return []() {
      tree t = tree::node(tree::leaf(), UINT64_C(7), tree::leaf());
      crane::fn<uint64_t(uint64_t)> f =
          [=, t = std::move(t)](uint64_t n) { return t.tree_sum() + n; };
      return apply_twice(std::move(f), 0);
    }();
  }();
  static inline const uint64_t test_tree_from_tree = []() {
    tree t = tree::node(tree::leaf(), UINT64_C(5), tree::leaf());
    return t.tree_from_tree().tree_sum();
  }();
  /// TEST 5: Complex fold that builds a tree from a list.
  static tree fold_left_tree(const mylist<uint64_t> &l, tree acc);
  static inline const uint64_t test_fold_tree = []() {
    mylist<uint64_t> l = mylist<uint64_t>::mycons(
        UINT64_C(1),
        mylist<uint64_t>::mycons(
            UINT64_C(2),
            mylist<uint64_t>::mycons(UINT64_C(3), mylist<uint64_t>::mynil())));
    return fold_left_tree(l, tree::leaf()).tree_sum();
  }();

  /// TEST 6: Concat two lists, using both in the result.
  template <typename A>
  static mylist<A> concat_flat(const mylist<mylist<A>> &ls) {
    // Explicit stack for the non-tail recursion of concat_flat.
    struct _call {
      const mylist<mylist<A>> *ls;
    };

    struct _after_concat_flat {
      mylist<A> l;
    };

    using _frame = std::variant<_call, _after_concat_flat>;
    mylist<A> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&ls});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [ls_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const mylist<mylist<A>> &ls = *ls_ptr;
        if (std::holds_alternative<typename mylist<mylist<A>>::Mynil>(ls.v())) {
          _result = mylist<A>::mynil();
        } else {
          const auto &[l, rest] =
              std::get<typename mylist<mylist<A>>::Mycons>(ls.v());
          _stack.emplace_back(_after_concat_flat{l});
          _stack.emplace_back(_call{rest.get()});
        }
      } else {
        auto [l] = std::move(std::get<_after_concat_flat>(_popped));
        _stack.pop_back();
        _result = l.myapp(std::move(_result));
      }
    }
    return _result;
  }

  static inline const uint64_t test_concat = []() {
    mylist<uint64_t> l1 = mylist<uint64_t>::mycons(
        UINT64_C(1),
        mylist<uint64_t>::mycons(UINT64_C(2), mylist<uint64_t>::mynil()));
    mylist<uint64_t> l2 = mylist<uint64_t>::mycons(
        UINT64_C(3),
        mylist<uint64_t>::mycons(UINT64_C(4), mylist<uint64_t>::mynil()));
    mylist<uint64_t> l3 = mylist<uint64_t>::mycons(
        UINT64_C(5),
        mylist<uint64_t>::mycons(UINT64_C(6), mylist<uint64_t>::mynil()));
    mylist<mylist<uint64_t>> ls =
        mylist<mylist<uint64_t>>::mycons(
            std::move(l1),
            mylist<mylist<uint64_t>>::mycons(
                std::move(l2),
                mylist<mylist<uint64_t>>::mycons(
                    std::move(l3), mylist<mylist<uint64_t>>::mynil())));
    return sum_list(concat_flat<uint64_t>(ls));
  }();
  static inline const uint64_t test_chain = []() {
    tree t = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
    return t.chain_transforms();
  }();
  /// TEST 8: Nested constructor building: build a list of trees using the same
  /// tree in different positions.
  static mylist<tree> build_tree_list(const tree &t, uint64_t n);
  static uint64_t sum_tree_list(const mylist<tree> &l);
  static inline const uint64_t test_build_tree_list = []() {
    tree t = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
    mylist<tree> trees = build_tree_list(t, 3);
    return sum_tree_list(trees);
  }();
  static inline const uint64_t test_triple_use =
      tree::node(tree::leaf(), UINT64_C(7), tree::leaf()).triple_use();
};
