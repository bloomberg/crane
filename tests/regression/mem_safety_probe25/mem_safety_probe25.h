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

struct MemSafetyProbe25 {
  /// Probe 25: Closure capture of match-bound value-type variables.
  ///
  /// Attack vector: When a function matches on a value type and returns a
  /// closure from inside the match branch, the closure captures
  /// structured-binding references (d_a0, d_a1, d_a2). After IIFE inlining,
  /// return_captures_by_value may miss the lambda inside the Smatch branches,
  /// leaving `&` capture. The closure then holds dangling references to the
  /// function's local structured bindings.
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

    /// TEST 8: Option wrapping a closure from match. Exercises different code
    /// path for returning closures through an inductive constructor.
    std::optional<crane::fn<uint64_t(uint64_t)>>
    match_closure_opt(bool b) const {
      tree _self_val = *this;
      if (b) {
        return std::make_optional<crane::fn<uint64_t(uint64_t)>>(
            crane::fn<uint64_t(uint64_t)>(
                [=, _self_val = std::move(_self_val)](uint64_t x) -> uint64_t {
                  if (std::holds_alternative<Leaf>(_self_val.v())) {
                    return x;
                  }
                  const auto &[l, v, r] = std::get<Node>(_self_val.v());
                  return x + l->tree_sum() + v + r->tree_sum();
                }));
      }
      return std::optional<crane::fn<uint64_t(uint64_t)>>();
    }

    /// TEST 7: Return closure from match that captures a tree child, then store
    /// it in a pair. Double-wrapping test.
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t> match_then_pair() const {
      tree _self_val = *this;
      crane::fn<uint64_t(uint64_t)> f =
          [=, _self_val = std::move(_self_val)](uint64_t x) -> uint64_t {
            if (std::holds_alternative<Leaf>(_self_val.v())) {
              return x;
            }
            const auto &[l, v, _] = std::get<Node>(_self_val.v());
            return x + l->tree_sum() + v;
          };
      return std::make_pair(std::move(f), this->tree_sum());
    }

    /// TEST 5: Deep match — closure captures grandchild of tree. ll is
    /// child-of-child, accessed via two levels of unique_ptr deref.
    uint64_t deep_match_closure(uint64_t x) const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return x;
      }
      const auto &[l, v, _] = std::get<Node>(this->v());
      if (std::holds_alternative<Leaf>(l->v())) {
        return x + v;
      }
      const auto &[ll, lv, _] = std::get<Node>(l->v());
      return x + ll->tree_sum() + lv + v;
    }

    /// TEST 4: Nested match returning closure. Both match levels contribute
    /// captured variables to the closure.
    uint64_t nested_match_closure(const tree &t2, uint64_t x) const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return x;
      }
      const auto &[l1, v1, _] = std::get<Node>(this->v());
      if (std::holds_alternative<Leaf>(t2.v())) {
        return x + v1;
      }
      const auto &[_, v2, r2] = std::get<Node>(t2.v());
      return x + l1->tree_sum() + v2 + r2->tree_sum();
    }

    /// TEST 3: Return PAIR of closures from match. Each closure captures
    /// different match-bound children.
    std::pair<crane::fn<uint64_t(uint64_t)>, crane::fn<uint64_t(uint64_t)>>
    pair_closures() const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return std::make_pair(
            crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }),
            crane::fn<uint64_t(uint64_t)>([](uint64_t x) { return x; }));
      }
      const auto &[l, _, r] = std::get<Node>(this->v());
      const tree &l_value = *l;
      const tree &r_value = *r;
      return std::make_pair(
          crane::fn<uint64_t(uint64_t)>([=, l_value = l_value](uint64_t x) {
            return x + l_value.tree_sum();
          }),
          crane::fn<uint64_t(uint64_t)>([=, r_value = r_value](uint64_t x) {
            return x + r_value.tree_sum();
          }));
    }

    /// TEST 2: Return closure from match branch — captures children. After IIFE
    /// inlining, the Smatch is at the top level, and return_captures_by_value
    /// may not traverse into it.
    uint64_t match_closure(uint64_t x) const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return x;
      }
      const auto &[l, v, r] = std::get<Node>(this->v());
      return x + l->tree_sum() + v + r->tree_sum();
    }

    /// TEST 1: Return closure that captures the whole tree parameter. The
    /// closure body calls tree_sum on t. If t is passed by const ref and the
    /// closure uses `&`, t's binding dangles when function returns. The test
    /// calls the closure AFTER the tree temporary is destroyed.
    uint64_t make_sum_fn(uint64_t x) const { return x + this->tree_sum(); }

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

  static inline const uint64_t test_make_sum_fn =
      tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                 tree::node(tree::leaf(), 11, tree::leaf()))
          .make_sum_fn(100);
  static inline const uint64_t test_match_closure =
      tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                 tree::node(tree::leaf(), 11, tree::leaf()))
          .match_closure(100);
  static inline const uint64_t test_pair_closures = []() {
    std::pair<crane::fn<uint64_t(uint64_t)>, crane::fn<uint64_t(uint64_t)>> p =
        tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                   tree::node(tree::leaf(), 11, tree::leaf()))
            .pair_closures();
    return p.first(UINT64_C(100)) + p.second(UINT64_C(200));
  }();
  static inline const uint64_t test_nested_match_closure =
      tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                 tree::node(tree::leaf(), 11,
                            tree::leaf()))
          .nested_match_closure(
              tree::node(tree::node(tree::leaf(), 2, tree::leaf()), 5,
                         tree::node(tree::leaf(), 8, tree::leaf())),
              100);
  static inline const uint64_t test_deep_match_closure =
      tree::node(tree::node(tree::node(tree::leaf(), 1, tree::leaf()), 2,
                            tree::node(tree::leaf(), 3, tree::leaf())),
                 10, tree::leaf())
          .deep_match_closure(100);

  /// TEST 6: Build a list of closures from recursive tree traversal. Each
  /// closure captures v from the current node. Tests whether closures stored in
  /// constructor fields are safe.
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

  static mylist<crane::fn<uint64_t(uint64_t)>> build_adders(const tree &t);
  static uint64_t apply_first(const mylist<crane::fn<uint64_t(uint64_t)>> &l,
                              uint64_t x);
  static inline const uint64_t test_build_adders = []() {
    mylist<crane::fn<uint64_t(uint64_t)>> adders =
        build_adders(tree::node(tree::leaf(), 42, tree::leaf()));
    return apply_first(adders, 100);
  }();
  static inline const uint64_t test_match_then_pair = []() {
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t> p =
        tree::node(tree::node(tree::leaf(), 4, tree::leaf()), 6,
                   tree::node(tree::leaf(), 9, tree::leaf()))
            .match_then_pair();
    return p.first(UINT64_C(100)) + p.second;
  }();
  static inline const uint64_t test_match_closure_opt = []() -> uint64_t {
    auto _cs =
        tree::node(tree::node(tree::leaf(), 2, tree::leaf()), 5,
                   tree::node(tree::leaf(), 8, tree::leaf()))
            .match_closure_opt(true);
    if (_cs.has_value()) {
      const crane::fn<uint64_t(uint64_t)> &f = *_cs;
      return f(UINT64_C(100));
    } else {
      return 0;
    }
  }();
};
