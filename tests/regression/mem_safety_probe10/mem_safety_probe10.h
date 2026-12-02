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

struct MemSafetyProbe10 {
  /// Probe 10: Recursive functions that RETURN closures. Tests whether
  /// return_captures_by_value processes lambdas correctly through
  /// loopification.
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

    /// TEST 8: Closure returned from function, capturing a TREE value. The tree
    /// is a value type with unique_ptr self-references. Tests whether `=`
    /// capture correctly deep-copies the tree.
    uint64_t make_tree_summer(uint64_t n) const { return this->tree_sum() + n; }

    /// TEST 5: Closure capturing value from OUTER match, returned from INNER
    /// match. Tests nested match + capture interaction.
    uint64_t nested_match_closure(bool b, uint64_t n) const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        return n;
      } else {
        const auto &[l, v, r] = std::get<tree::Node>(this->v());
        if (b) {
          return l->tree_sum() + v + n;
        }
        return r->tree_sum() + v + n;
      }
    }

    /// TEST 1: Recursive function that returns a closure. Each level composes
    /// the closure from recursive results. After loopification, these closures
    /// are assigned to _result, not returned via Sreturn.
    uint64_t tree_to_adder(uint64_t x) const {
      if (std::holds_alternative<tree::Leaf>(this->v())) {
        return x;
      } else {
        const auto &[l, v, r] = std::get<tree::Node>(this->v());
        crane::fn<uint64_t(uint64_t)> fl =
            [&](uint64_t _x0) -> uint64_t { return l->tree_to_adder(_x0); };
        crane::fn<uint64_t(uint64_t)> fr =
            [&](uint64_t _x0) -> uint64_t { return r->tree_to_adder(_x0); };
        return fl(v + fr(x));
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
  static inline const uint64_t test_tree_adder = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                        UINT64_C(20),
                        tree::node(tree::leaf(), UINT64_C(30), tree::leaf()));
    return t.tree_to_adder(UINT64_C(5));
  }();
  /// TEST 2: Build closures during list traversal, where each closure captures
  /// the HEAD of the list and the closure from the previous step.
  static uint64_t chain_adders(const mylist<uint64_t> &l,
                               const crane::fn<uint64_t(uint64_t)> &acc,
                               uint64_t x);
  static inline const uint64_t test_chain = []() {
    mylist<uint64_t> l = mylist<uint64_t>::mycons(
        UINT64_C(10),
        mylist<uint64_t>::mycons(
            UINT64_C(20),
            mylist<uint64_t>::mycons(UINT64_C(30), mylist<uint64_t>::mynil())));
    return chain_adders(l, [](uint64_t x) { return x; }, 7);
  }();
  /// TEST 3: Recursive function returning a list of closures. Each closure
  /// captures the tree node's value and subtrees.
  static mylist<crane::fn<uint64_t(uint64_t)>> collect_adders(const tree &t);
  static inline const uint64_t test_collect_adders = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(5), tree::leaf()),
                        UINT64_C(10),
                        tree::node(tree::leaf(), UINT64_C(15), tree::leaf()));
    return sum_fns(collect_adders(t));
  }();
  /// TEST 4: Closure returned from nested match. Tests return_captures_by_value
  /// through Sif branches.
  static uint64_t choose_fn(std::optional<bool> o, uint64_t v, uint64_t n);
  static inline const uint64_t test_choose = []() {
    crane::fn<uint64_t(uint64_t)> f1 = [](uint64_t _x0) -> uint64_t {
      return choose_fn(std::make_optional<bool>(true), 10, _x0);
    };
    crane::fn<uint64_t(uint64_t)> f2 = [](uint64_t _x0) -> uint64_t {
      return choose_fn(std::make_optional<bool>(false), 3, _x0);
    };
    crane::fn<uint64_t(uint64_t)> f3 = [](uint64_t _x0) -> uint64_t {
      return choose_fn(std::optional<bool>(), 99, _x0);
    };
    return f1(UINT64_C(5)) + f2(UINT64_C(7)) + f3(UINT64_C(42));
  }();
  static inline const uint64_t test_nested = []() {
    return []() {
      tree t = tree::node(tree::node(tree::leaf(), UINT64_C(5), tree::leaf()),
                          UINT64_C(10),
                          tree::node(tree::leaf(), UINT64_C(15), tree::leaf()));
      crane::fn<uint64_t(uint64_t)> f1 = [=](uint64_t _x0) -> uint64_t {
        return t.nested_match_closure(true, _x0);
      };
      crane::fn<uint64_t(uint64_t)> f2 = [&](uint64_t _x0) -> uint64_t {
        return t.nested_match_closure(false, _x0);
      };
      return f1(UINT64_C(0)) + f2(UINT64_C(0));
    }();
  }();
  /// TEST 6: Function returning closure in pair. Tests pair construction with
  /// closure.
  static std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t>
  pair_with_fn(uint64_t n);
  static inline const uint64_t test_pair_fn = []() {
    std::pair<crane::fn<uint64_t(uint64_t)>, uint64_t> p = pair_with_fn(10);
    return p.first(UINT64_C(5)) + p.second;
  }();
  /// TEST 7: Mutually recursive functions using a fixpoint where one captures
  /// the other's result as a closure.
  static mylist<crane::fn<uint64_t(uint64_t)>> build_tree_fns(const tree &t,
                                                              uint64_t depth);
  static inline const uint64_t test_tree_fns = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(3), tree::leaf()),
                        UINT64_C(7),
                        tree::node(tree::leaf(), UINT64_C(11), tree::leaf()));
    return sum_fns(build_tree_fns(t, 2));
  }();
  static inline const uint64_t test_tree_capture = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(100), tree::leaf()),
                        UINT64_C(200),
                        tree::node(tree::leaf(), UINT64_C(300), tree::leaf()));
    return t.make_tree_summer(UINT64_C(0));
  }();
};
