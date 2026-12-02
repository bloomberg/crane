#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct MemSafetyProbe11 {
  /// Probe 11: Closure escape through ACCUMULATOR in loopified tail-recursive
  /// functions, specifically testing the interaction between the new flatten
  /// optimization (make_owned_param_matches) and closure capture in match
  /// branches.
  ///
  /// Key attack vector: A tail-recursive function with an accumulator that
  /// stores closures. Each closure captures a unique_ptr field from the match
  /// destructuring. After loopification, the match uses v_mut() and mutable
  /// bindings. If closures capture mutable bindings by reference and the field
  /// is later moved, we get use-after-move.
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

  static uint64_t sum_fns(const mylist<crane::fn<uint64_t(uint64_t)>> &l);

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

    /// TEST 6: Function that matches on a tree AND returns a closure that
    /// RETURNS A TREE. Tests capture of value types in returned closures where
    /// the return type contains unique_ptr.
    tree tree_transformer(uint64_t n) const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        return tree::node(tree::leaf(), n, tree::leaf());
      } else {
        const auto &[l, v, r] = std::get<tree::Node>(this->v());
        return tree::node(crane::shared_child(l), v + n,
                          crane::shared_child(r));
      }
    }

    /// TEST 4: Closure capturing pattern variables from a NESTED match. The
    /// outer match destructs a tree, the inner match destructs a list. Tests
    /// pre-copy across nested match scopes.
    uint64_t nested_capture(const mylist<uint64_t> &l, uint64_t n) const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        return n;
      } else {
        const auto &[lt, v, rt] = std::get<tree::Node>(this->v());
        if (std::holds_alternative<mylist<uint64_t>::Mynil>(l.v())) {
          return v + n;
        } else {
          const auto &[h, _] = std::get<mylist<uint64_t>::Mycons>(l.v());
          return lt->tree_sum() + rt->tree_sum() + h + v + n;
        }
      }
    }

    uint64_t tree_depth() const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tree_depth.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_depth {
        const tree *r;
      };

      struct _after_second_tree_depth {
        uint64_t tree_depth_result;
      };

      using _frame = std::variant<_call, _after_first_tree_depth,
                                  _after_second_tree_depth>;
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
            const auto &[l, _, r] = std::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_tree_depth{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_depth>(_popped)) {
          auto [r_ptr] = std::move(std::get<_after_first_tree_depth>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          uint64_t dl = _result;
          _stack.emplace_back(_after_second_tree_depth{dl});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [dl] = std::move(std::get<_after_second_tree_depth>(_popped));
          _stack.pop_back();
          _result = UINT64_C(1) + (dl <= _result ? _result : dl);
        }
      }
      return _result;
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

  /// TEST 1: Accumulate closures that capture BOTH subtrees. Each closure uses
  /// tree_sum on both l and r. Both subtrees are also used in recursive calls.
  /// After loopification with flatten, the subtrees' unique_ptrs may be moved
  /// into continuation frames.
  static mylist<crane::fn<uint64_t(uint64_t)>>
  collect_dual_captures(const tree &t,
                        mylist<crane::fn<uint64_t(uint64_t)>> acc);
  static inline const uint64_t test_dual_capture = []() {
    tree t = tree::node(
        tree::node(tree::leaf(), UINT64_C(5), tree::leaf()), UINT64_C(10),
        tree::node(tree::leaf(), UINT64_C(15),
                   tree::node(tree::leaf(), UINT64_C(20), tree::leaf())));
    return sum_fns(collect_dual_captures(
        t, mylist<crane::fn<uint64_t(uint64_t)>>::mynil()));
  }();
  /// TEST 2: Closure captures the TAIL of the list (unique_ptr field). Each
  /// closure computes length of the tail. After loopification, the tail pointer
  /// may be moved.
  static mylist<crane::fn<uint64_t(uint64_t)>>
  capture_tails(const mylist<uint64_t> &l,
                mylist<crane::fn<uint64_t(uint64_t)>> acc);
  static inline const uint64_t test_capture_tails = []() {
    mylist<uint64_t> l =
        mylist<uint64_t>::mycons(
            UINT64_C(100),
            mylist<uint64_t>::mycons(
                UINT64_C(200), mylist<uint64_t>::mycons(
                                   UINT64_C(300), mylist<uint64_t>::mynil())));
    return sum_fns(
        capture_tails(l, mylist<crane::fn<uint64_t(uint64_t)>>::mynil()));
  }();
  /// TEST 3: Closure captures a SUBTREE, but the subtree is ALSO passed to a
  /// recursive call AND used in the continuation. Tests whether the
  /// clone/pre-copy mechanism handles triple use.
  static mylist<crane::fn<uint64_t(uint64_t)>>
  triple_use_tree(const tree &t, mylist<crane::fn<uint64_t(uint64_t)>> acc);
  static inline const uint64_t test_triple_use = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(3), tree::leaf()),
                        UINT64_C(7),
                        tree::node(tree::leaf(), UINT64_C(11), tree::leaf()));
    return sum_fns(
        triple_use_tree(t, mylist<crane::fn<uint64_t(uint64_t)>>::mynil()));
  }();
  static inline const uint64_t test_nested_capture = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                        UINT64_C(20),
                        tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    mylist<uint64_t> l = mylist<uint64_t>::mycons(
        UINT64_C(5),
        mylist<uint64_t>::mycons(UINT64_C(99), mylist<uint64_t>::mynil()));
    return t.nested_capture(std::move(l), UINT64_C(7));
  }();
  /// TEST 5: Tail-recursive function with two accumulators, one of which stores
  /// closures that capture the other. Tests whether accumulator values are
  /// properly captured.
  static mylist<crane::fn<uint64_t(uint64_t)>>
  dual_accum(const mylist<uint64_t> &l, uint64_t sum_acc,
             mylist<crane::fn<uint64_t(uint64_t)>> fn_acc);
  static inline const uint64_t test_dual_accum = []() {
    mylist<uint64_t> l = mylist<uint64_t>::mycons(
        UINT64_C(10),
        mylist<uint64_t>::mycons(
            UINT64_C(20),
            mylist<uint64_t>::mycons(UINT64_C(30), mylist<uint64_t>::mynil())));
    return sum_fns(
        dual_accum(l, 0, mylist<crane::fn<uint64_t(uint64_t)>>::mynil()));
  }();
  static inline const uint64_t test_tree_transformer = []() {
    return []() {
      tree t = tree::node(tree::node(tree::leaf(), UINT64_C(5), tree::leaf()),
                          UINT64_C(10),
                          tree::node(tree::leaf(), UINT64_C(15), tree::leaf()));
      crane::fn<tree(uint64_t)> f =
          [&](uint64_t _x0) -> tree { return t.tree_transformer(_x0); };
      tree t2 = f(UINT64_C(100));
      return t2.tree_sum();
    }();
  }();
};
