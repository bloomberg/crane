#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct MemSafetyProbe26 {
  /// Probe 26: Closures stored in inductives capturing match-bound tree data.
  ///
  /// Attack vector: Force creation of actual closure objects (not inlined) by
  /// storing them in inductive constructors. The closures capture tree children
  /// from match bindings, which are structured binding references to unique_ptr
  /// fields. If Crane fails to create explicit value copies, the closures hold
  /// dangling references.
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

    /// TEST 8: Conditional closure creation — match result determines which
    /// closure to store. Both branches create closures that capture tree data.
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
    conditional_closure(uint64_t n) const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return std::make_pair(
            crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }),
            UINT64_C(0));
      }
      const auto &[l, v, r] = std::get<Node>(this->v());
      const tree &l_value = *l;
      const tree &r_value = *r;
      if (n <= v) {
        return std::make_pair(
            crane::fn<uint64_t(uint64_t)>([=, l_value = l_value](uint64_t x) {
              return x + l_value.tree_sum();
            }),
            v);
      }
      return std::make_pair(
          crane::fn<uint64_t(uint64_t)>([=, r_value = r_value](uint64_t x) {
            return x + r_value.tree_sum();
          }),
          v);
    }

    /// TEST 7: Closure captures tree child and also uses it immediately in an
    /// expression — tests clone independence under shared access.
    std::pair<crane::fn<uint64_t(uint64_t)>, tree>
    shared_child_closure() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return std::make_pair(
            crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }),
            tree::leaf());
      }
      const auto &[l, _, _] = std::get<Node>(this->v());
      const tree &l_value = *l;
      return std::make_pair(
          crane::fn<uint64_t(uint64_t)>([=, l_value = l_value](uint64_t x) {
            return x + l_value.tree_sum();
          }),
          l_value);
    }

    /// TEST 6: Closure captures grandchild — two levels of deref. ll is
    /// accessed via l which is accessed via t.
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
    deep_closure_pair() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return std::make_pair(
            crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }),
            UINT64_C(0));
      }
      const auto &[l, v, _] = std::get<Node>(this->v());
      if (std::holds_alternative<Leaf>(l->v())) {
        return std::make_pair(
            crane::fn<uint64_t(uint64_t)>([=](uint64_t x) { return x + v; }),
            UINT64_C(0));
      }
      const auto &[ll, lv, lr] = std::get<Node>(l->v());
      const tree &ll_value = *ll;
      return std::make_pair(
          crane::fn<uint64_t(uint64_t)>([=, ll_value = ll_value](uint64_t x) {
            return x + ll_value.tree_sum() + lv;
          }),
          v + lr->tree_sum());
    }

    /// TEST 5: Closure captures tree child, then child is also used elsewhere
    /// in the same expression. Tests whether clone is independent of the
    /// original.
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t> closure_and_sum() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return std::make_pair(
            crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }),
            UINT64_C(0));
      }
      const auto &[l, v, r] = std::get<Node>(this->v());
      const tree &l_value = *l;
      return std::make_pair(
          crane::fn<uint64_t(uint64_t)>([=, l_value = l_value](uint64_t x) {
            return x + l_value.tree_sum();
          }),
          l_value.tree_sum() + v + r->tree_sum());
    }

    /// TEST 3: Closure stored in option, captures tree children. The option
    /// prevents inlining.
    std::optional<crane::fn<uint64_t(uint64_t)>> match_to_option() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return std::optional<crane::fn<uint64_t(uint64_t)>>();
      }
      const auto &[l, v, r] = std::get<Node>(this->v());
      const tree &l_value = *l;
      const tree &r_value = *r;
      return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
          crane::fn<uint64_t(uint64_t)>(
              [=, l_value = l_value, r_value = r_value](uint64_t x) {
                return x + l_value.tree_sum() + v + r_value.tree_sum();
              }));
    }

    /// TEST 2: Two closures in a pair, each captures a different child. Tests
    /// that both children are correctly cloned into their respective closures.
    std::pair<crane::fn<uint64_t(uint64_t)>, crane::fn<uint64_t(uint64_t)>>
    split_closures() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return std::make_pair(
            crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }),
            crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }));
      }
      const auto &[l, v, r] = std::get<Node>(this->v());
      const tree &l_value = *l;
      const tree &r_value = *r;
      return std::make_pair(
          crane::fn<uint64_t(uint64_t)>([=, l_value = l_value](uint64_t x) {
            return x + l_value.tree_sum() + v;
          }),
          crane::fn<uint64_t(uint64_t)>([=, r_value = r_value](uint64_t x) {
            return x + v + r_value.tree_sum();
          }));
    }

    /// TEST 1: Closure stored in pair, captures tree children from match. The
    /// closure captures l and r — tree children accessed via unique_ptr. The
    /// test constructs the pair, then calls the closure after the original tree
    /// temporary is destroyed.
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t> match_to_pair() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return std::make_pair(
            crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }),
            UINT64_C(0));
      }
      const auto &[l, v, r] = std::get<Node>(this->v());
      const tree &l_value = *l;
      const tree &r_value = *r;
      return std::make_pair(
          crane::fn<uint64_t(uint64_t)>(
              [=, l_value = l_value, r_value = r_value](uint64_t x) {
                return x + l_value.tree_sum() + r_value.tree_sum();
              }),
          v);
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

  static inline const uint64_t test_match_to_pair = []() {
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t> p =
        tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                   tree::node(tree::leaf(), 11, tree::leaf()))
            .match_to_pair();
    return p.first(UINT64_C(100)) + p.second;
  }();
  static inline const uint64_t test_split_closures = []() {
    std::pair<crane::fn<uint64_t(uint64_t)>, crane::fn<uint64_t(uint64_t)>> p =
        tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                   tree::node(tree::leaf(), 11, tree::leaf()))
            .split_closures();
    return p.first(UINT64_C(100)) + p.second(UINT64_C(200));
  }();
  static inline const uint64_t test_match_to_option = []() -> uint64_t {
    auto _cs =
        tree::node(tree::node(tree::leaf(), 2, tree::leaf()), 5,
                   tree::node(tree::leaf(), 8, tree::leaf()))
            .match_to_option();
    if (_cs.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *_cs;
      return f(UINT64_C(100));
    } else {
      return 0;
    }
  }();

  /// TEST 4: Recursive function building list of closures. Each closure
  /// captures tree children from its level.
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

  static mylist<crane::fn<uint64_t(uint64_t)>>
  build_tree_closures(const tree &t);
  static uint64_t
  apply_first_closure(const mylist<crane::fn<uint64_t(uint64_t)>> &l,
                      uint64_t x);
  static inline const uint64_t test_build_tree_closures = []() {
    mylist<crane::fn<uint64_t(uint64_t)>> closures = build_tree_closures(
        tree::node(tree::node(tree::leaf(), 4, tree::leaf()), 6,
                   tree::node(tree::leaf(), 9, tree::leaf())));
    return apply_first_closure(closures, 100);
  }();
  static inline const uint64_t test_closure_and_sum = []() {
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t> p =
        tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                   tree::node(tree::leaf(), 11,
                              tree::leaf()))
            .closure_and_sum();
    return p.first(UINT64_C(100)) + p.second;
  }();
  static inline const uint64_t test_deep_closure_pair = []() {
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t> p =
        tree::node(tree::node(tree::node(tree::leaf(), 1, tree::leaf()), 2,
                              tree::node(tree::leaf(), 3, tree::leaf())),
                   10, tree::leaf())
            .deep_closure_pair();
    return p.first(UINT64_C(100)) + p.second;
  }();
  static inline const uint64_t test_shared_child_closure = []() {
    std::pair<crane::fn<uint64_t(uint64_t)>, tree> p =
        tree::node(tree::node(tree::leaf(), 5, tree::leaf()), 10,
                   tree::leaf())
            .shared_child_closure();
    return p.first(UINT64_C(100)) + p.second.tree_sum();
  }();
  static inline const uint64_t test_conditional_closure = []() {
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t> p1 =
        tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                   tree::node(tree::leaf(), 11,
                              tree::leaf()))
            .conditional_closure(5);
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t> p2 =
        tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                   tree::node(tree::leaf(), 11,
                              tree::leaf()))
            .conditional_closure(10);
    return p1.first(UINT64_C(100)) + p1.second + p2.first(UINT64_C(200)) +
           p2.second;
  }();
};
