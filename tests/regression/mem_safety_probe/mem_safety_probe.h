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

struct MemSafetyProbe {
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

    /// ---- TEST 11: Closure captures two different tree values ---- A function
    /// that creates a closure capturing TWO different trees. Both must be
    /// correctly cloned or captured by value.
    uint64_t combine_trees(const tree &t2, uint64_t x) const {
      return this->sum_values(x) + t2.sum_values(x);
    }

    /// ---- TEST 9: Map tree with closure ---- Recursive function that passes a
    /// closure through recursive calls. The closure must remain valid across
    /// all recursive invocations.
    ///
    /// @tparam F0 callable for parameter @p f
    template <typename F0>
      requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t &>
    tree map_tree(F0 &&f) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of map_tree.
      struct _call {
        const tree *_self;
      };

      struct _after_first_map_tree {
        uint64_t v;
        const tree *r;
      };

      struct _after_second_map_tree {
        uint64_t v;
        tree map_tree_result;
      };

      using _frame =
          std::variant<_call, _after_first_map_tree, _after_second_map_tree>;
      tree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = tree::leaf();
          } else {
            const auto &[l, v, r] = std::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_map_tree{v, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_map_tree>(_popped)) {
          auto [v, r_ptr] = std::move(std::get<_after_first_map_tree>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_map_tree{v, std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [v, map_tree_result] =
              std::move(std::get<_after_second_map_tree>(_popped));
          _stack.pop_back();
          _result =
              tree::node(std::move(map_tree_result), f(v), std::move(_result));
        }
      }
      return _result;
    }

    /// ---- TEST 3: Closure in pair construction ---- Tests whether pair/tuple
    /// construction with closures handles capture correctly.
    std::pair<crane::fn<uint64_t(uint64_t)>, crane::fn<uint64_t(uint64_t)>>
    pair_of_closures() const {
      tree _self_val = *this;
      return std::make_pair(
          crane::fn<uint64_t(uint64_t)>([=, _self_val = std::move(_self_val)](
              uint64_t _x0) -> uint64_t { return _self_val.sum_values(_x0); }),
          crane::fn<uint64_t(uint64_t)>([](uint64_t n) { return n; }));
    }

    /// Sum all values in a tree, plus an accumulator.
    uint64_t sum_values(uint64_t x) const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        return x;
      } else {
        const auto &[l, v, r] = std::get<tree::Node>(this->v());
        auto &&_sv0 = *l;
        if (std::holds_alternative<tree::Leaf>(_sv0.v())) {
          return v + x;
        } else {
          const auto &[_, lv, _] = std::get<tree::Node>(_sv0.v());
          auto &&_sv1 = *r;
          if (std::holds_alternative<tree::Leaf>(_sv1.v())) {
            return lv + x;
          } else {
            const auto &[_, rv, _] = std::get<tree::Node>(_sv1.v());
            return lv + rv + v + x;
          }
        }
      }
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

  /// A wrapper for closures.
  struct fn_box {
    // DATA
    crane::fn<uint64_t(uint64_t)> a0;

    // ACCESSORS
    fn_box clone() const { return {a0}; }

    // CREATORS
    static fn_box box(crane::fn<uint64_t(uint64_t)> a0) {
      return {std::move(a0)};
    }

    uint64_t apply_box(uint64_t x) const {
      const auto &[f] = *this;
      return f(x);
    }

    template <typename P, typename F0> P fn_box_rec(F0 &&f) const {
      return this->template fn_box_rect<P>(f);
    }

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &,
                                     const crane::fn<uint64_t(uint64_t)> &>
    P fn_box_rect(F0 &&f) const {
      const auto &[n] = *this;
      return f(n);
    }
  };

  /// Custom list type.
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

  /// ---- TEST 1: Higher-order function calling closure multiple times ---- If
  /// f is a partial application with `&` capture and apply_twice calls it
  /// twice, the second call would use a moved-from value.
  ///
  /// @tparam F0 callable for parameter @p f
  template <typename F0>
    requires std::is_invocable_r_v<uint64_t, F0 &, uint64_t> &&
             std::is_invocable_r_v<uint64_t, F0 &, uint64_t &>
  static uint64_t apply_twice(F0 &&f, uint64_t x) {
    return f(f(x));
  }

  static inline const uint64_t test_hof_double = []() {
    return []() {
      tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                          UINT64_C(20),
                          tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
      crane::fn<uint64_t(uint64_t)> f =
          [=, t = std::move(t)](uint64_t _x0) -> uint64_t {
            return t.sum_values(_x0);
          };
      return apply_twice(std::move(f), 0);
    }();
  }();
  /// ---- TEST 2: Build list of closures from tree branches ---- Each closure
  /// captures a tree value via partial application. The closures must survive
  /// after the function returns.
  static mylist<crane::fn<uint64_t(uint64_t)>>
  build_adders(const mylist<tree> &trees);
  static uint64_t apply_all(const mylist<crane::fn<uint64_t(uint64_t)>> &fns,
                            uint64_t x);
  static inline const uint64_t test_closure_list = []() {
    tree t1 = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
    tree t2 = tree::node(tree::leaf(), UINT64_C(20), tree::leaf());
    tree t3 = tree::node(tree::leaf(), UINT64_C(30), tree::leaf());
    mylist<crane::fn<uint64_t(uint64_t)>> fns =
        build_adders(mylist<tree>::mycons(
            std::move(t1),
            mylist<tree>::mycons(
                std::move(t2),
                mylist<tree>::mycons(std::move(t3), mylist<tree>::mynil()))));
    return apply_all(fns, 5);
  }();
  static inline const uint64_t test_pair_closures = []() {
    tree t = tree::node(tree::leaf(), UINT64_C(42), tree::leaf());
    std::pair<crane::fn<uint64_t(uint64_t)>, crane::fn<uint64_t(uint64_t)>> p =
        t.pair_of_closures();
    return p.first(UINT64_C(10)) + p.second(UINT64_C(100));
  }();
  /// ---- TEST 4: Fold composing closures ---- Each iteration wraps the
  /// accumulator in a new closure that captures a tree value. Tests deep
  /// closure chaining with value type captures.
  static uint64_t fold_compose(const mylist<tree> &trees,
                               const crane::fn<uint64_t(uint64_t)> &acc,
                               uint64_t x);
  static inline const uint64_t test_fold_compose = []() {
    tree t1 = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
    tree t2 = tree::node(tree::leaf(), UINT64_C(20), tree::leaf());
    return fold_compose(
        mylist<tree>::mycons(
            std::move(t1),
            mylist<tree>::mycons(std::move(t2), mylist<tree>::mynil())),
        [](uint64_t n) { return n; },
        5);
  }();
  /// ---- TEST 5: Partial application + match scrutinee reuse ---- f captures t
  /// by partial application, then t is used as a match scrutinee. The escape
  /// analysis must handle this correctly.
  static uint64_t match_partial(tree t);
  static inline const uint64_t test_match_partial = match_partial(tree::node(
      tree::node(tree::leaf(), UINT64_C(10), tree::leaf()), UINT64_C(20),
      tree::node(tree::leaf(), UINT64_C(30), tree::leaf())));
  /// ---- TEST 6: Deep currying chain ---- Multi-level partial application
  /// where each level binds a new value.
  static uint64_t add3(uint64_t a, uint64_t b, uint64_t c);
  static inline const uint64_t test_deep_curry = []() {
    tree t = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
    uint64_t v = t.sum_values(UINT64_C(0));
    return add3(v, 20, 30);
  }();
  /// ---- TEST 7: Store partial application in Box, then apply twice ---- The
  /// Box stores a closure. If the closure uses `&` capture, the Box holds
  /// dangling references after make_box returns.
  static fn_box make_box(tree t);
  static inline const uint64_t test_box_apply_twice = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                        UINT64_C(20),
                        tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    fn_box b = make_box(std::move(t));
    return b.apply_box(UINT64_C(0)) + b.apply_box(UINT64_C(99));
  }();
  /// ---- TEST 8: Two closures capture the same tree ---- Both must
  /// independently own data. The second partial application should not move the
  /// tree.
  static inline const uint64_t test_dual_capture = []() {
    return []() {
      tree t = tree::node(tree::leaf(), UINT64_C(42), tree::leaf());
      crane::fn<uint64_t(uint64_t)> f =
          [=](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
      crane::fn<uint64_t(uint64_t)> g =
          [&](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
      return f(UINT64_C(1)) + g(UINT64_C(2));
    }();
  }();
  static inline const uint64_t test_map_tree = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                        UINT64_C(20),
                        tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    tree t2 = t.map_tree([](uint64_t n) { return n + 1; });
    return t2.sum_values(UINT64_C(0));
  }();
  /// ---- TEST 10: Partial application stored in Box via match ---- The partial
  /// application captures a match-bound tree value and is stored in a Box.
  /// Tests closure escape through constructor inside match.
  static fn_box box_from_match(const tree &t);
  static inline const uint64_t test_box_from_match = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                        UINT64_C(20),
                        tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    fn_box b = box_from_match(t);
    return b.apply_box(UINT64_C(5));
  }();
  static inline const uint64_t test_combine = []() {
    tree t1 = tree::node(tree::leaf(), UINT64_C(10), tree::leaf());
    tree t2 = tree::node(tree::leaf(), UINT64_C(20), tree::leaf());
    return t1.combine_trees(std::move(t2), UINT64_C(5));
  }();
  /// ---- TEST 12: Chain of partial applications with intermediate let ---- f
  /// captures t, then g uses f's result to build another closure. Tests that
  /// intermediate values are properly kept alive.
  static inline const uint64_t test_chain_partial = []() {
    return []() {
      tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                          UINT64_C(20),
                          tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
      crane::fn<uint64_t(uint64_t)> f =
          [&](uint64_t _x0) -> uint64_t { return t.sum_values(_x0); };
      uint64_t v = f(UINT64_C(0));
      return add3(v, 100, 200);
    }();
  }();
};
