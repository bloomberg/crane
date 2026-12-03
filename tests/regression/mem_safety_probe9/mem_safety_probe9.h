#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <utility>
#include <variant>

struct MemSafetyProbe9 {
  /// These tests probe patterns where closures accumulate during tree
  /// traversal. Each closure captures subtrees (unique_ptr fields) that are
  /// also used in recursive calls. The captures must be independent clones.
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

    /// TEST 5: Mutual use pattern — the left subtree is used to compute a value
    /// that's passed to a closure that captures the right subtree.
    uint64_t cross_capture() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return 0;
      }
      const auto &[l, v, r] = std::get<Node>(this->v());
      const tree &r_value = *r;
      uint64_t lsum = l->tree_sum();
      crane::fn<uint64_t(uint64_t)> f =
          [=, r_value = r_value](uint64_t n) { return r_value.tree_sum() + n; };
      return f(lsum) + f(v);
    }

    /// TEST 4: Closures that capture a tree AND its subtrees independently —
    /// tests that cloning produces independent copies. Modify one subtree's
    /// computation after capture.
    uint64_t triple_capture() const {
      tree _self_val = *this;
      if (std::holds_alternative<Leaf>(this->v())) {
        return 0;
      }
      const auto &[l, _, r] = std::get<Node>(this->v());
      const tree &l_value = *l;
      const tree &r_value = *r;
      crane::fn<uint64_t(uint64_t)> f1 =
          [=, l_value = l_value](uint64_t) { return l_value.tree_sum(); };
      crane::fn<uint64_t(uint64_t)> f2 =
          [=, r_value = r_value](uint64_t) { return r_value.tree_sum(); };
      crane::fn<uint64_t(uint64_t)> f3 =
          [=, _self_val = std::move(_self_val)](uint64_t) {
            return _self_val.tree_sum();
          };
      return f1(UINT64_C(0)) + f2(UINT64_C(0)) + f3(UINT64_C(0));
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

    static mylist<A> of(std::initializer_list<A> xs) {
      mylist<A> l = mylist<A>::mynil();
      for (auto &x : std::views::reverse(xs)) {
        l = mylist<A>::mycons(x, std::move(l));
      }
      return l;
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

  static uint64_t sum_fns(const mylist<crane::fn<uint64_t(uint64_t)>> &l);
  /// TEST 1: Collect closures that each capture a subtree. Both l and r are
  /// captured AND used in recursive calls.
  static mylist<crane::fn<uint64_t(uint64_t)>>
  collect_subtree_sums(const tree &t,
                       mylist<crane::fn<uint64_t(uint64_t)>> acc);
  static inline const uint64_t test_collect = []() {
    tree t = tree::node(tree::node(tree::leaf(), 5, tree::leaf()), 10,
                        tree::node(tree::leaf(), 15,
                                   tree::node(tree::leaf(), 20, tree::leaf())));
    mylist<crane::fn<uint64_t(uint64_t)>> fns =
        collect_subtree_sums(t, mylist<crane::fn<uint64_t(uint64_t)>>::mynil());
    return sum_fns(fns);
  }();
  /// TEST 2: Similar but each closure captures ONLY the left subtree. The left
  /// subtree is shared between closure and recursive call.
  static mylist<crane::fn<uint64_t(uint64_t)>>
  collect_left_sums(const tree &t, mylist<crane::fn<uint64_t(uint64_t)>> acc);
  static inline const uint64_t test_left_sums = []() {
    tree t = tree::node(
        tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7, tree::leaf()),
        10, tree::node(tree::leaf(), 15, tree::leaf()));
    mylist<crane::fn<uint64_t(uint64_t)>> fns =
        collect_left_sums(t, mylist<crane::fn<uint64_t(uint64_t)>>::mynil());
    return sum_fns(fns);
  }();
  /// TEST 3: Build closures from list where each closure captures the tail and
  /// a computed value.
  static mylist<crane::fn<uint64_t(uint64_t)>>
  list_accum_closures(const mylist<uint64_t> &l,
                      mylist<crane::fn<uint64_t(uint64_t)>> acc);
  static inline const uint64_t test_list_accum = []() {
    mylist<uint64_t> l = mylist<uint64_t>::of({10, 20, 30});
    mylist<crane::fn<uint64_t(uint64_t)>> fns =
        list_accum_closures(l, mylist<crane::fn<uint64_t(uint64_t)>>::mynil());
    return sum_fns(fns);
  }();
  static inline const uint64_t test_triple =
      tree::node(tree::node(tree::leaf(), 10, tree::leaf()), 20,
                 tree::node(tree::leaf(), 30, tree::leaf()))
          .triple_capture();
  static inline const uint64_t test_cross =
      tree::node(tree::node(tree::leaf(), 5, tree::leaf()), 10,
                 tree::node(tree::leaf(), 15, tree::leaf()))
          .cross_capture();
  /// TEST 6: Stress test — large tree, many closures.
  static tree make_balanced(uint64_t n);
  static inline const uint64_t test_stress = []() {
    tree t = make_balanced(5);
    mylist<crane::fn<uint64_t(uint64_t)>> fns =
        collect_left_sums(t, mylist<crane::fn<uint64_t(uint64_t)>>::mynil());
    return sum_fns(fns);
  }();
};
