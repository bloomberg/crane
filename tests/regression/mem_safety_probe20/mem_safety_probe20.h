#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct MemSafetyProbe20 {
  /// Probe 20: Closures wrapped in data structures + if/match return.
  ///
  /// Attack vector: return_captures_by_value (translation.ml:1220-1227) only
  /// processes top-level Sreturn statements. If we wrap closures inside a data
  /// structure (preventing uncurrying) and return them from inside an if/match,
  /// the outer List.map matches `s -> s` and the lambdas remain `&`, creating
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

  /// Wrapper type: wraps a closure in a data structure to prevent the function
  /// from being fully uncurried.
  struct wrapped {
    // DATA
    crane::fn<uint64_t(uint64_t)> a0;

    // ACCESSORS
    wrapped clone() const { return {a0}; }

    // CREATORS
    static wrapped wrap(crane::fn<uint64_t(uint64_t)> a0) {
      return {std::move(a0)};
    }

    uint64_t unwrap(uint64_t x) const {
      const auto &[f] = *this;
      return f(x);
    }

    template <typename P, typename F0> P wrapped_rec(F0 &&f) const {
      return this->template wrapped_rect<P>(f);
    }

    template <typename P, typename F0>
      requires std::is_invocable_r_v<P, F0 &,
                                     const crane::fn<uint64_t(uint64_t)> &>
    P wrapped_rect(F0 &&f) const {
      const auto &[n] = *this;
      return f(n);
    }
  };

  /// TEST 1: Return wrapped closure from if-branch. The if becomes top-level
  /// Sif. return_captures_by_value sees Sif, matches `s -> s`, leaves lambda as
  /// `&`.
  static wrapped wrap_if(tree t, bool b);
  static inline const uint64_t test_wrap_if = []() {
    wrapped w =
        wrap_if(tree::node(tree::leaf(), UINT64_C(42), tree::leaf()), true);
    return w.unwrap(UINT64_C(0));
  }();
  /// TEST 2: Return wrapped closure from match on custom type.
  enum class Choice { CLEFT, CRIGHT };

  template <typename P> static P choice_rect(P f, P f0, Choice c) {
    switch (c) {
    case Choice::CLEFT: {
      return f;
    }
    case Choice::CRIGHT: {
      return f0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P choice_rec(P f, P f0, Choice c) {
    return choice_rect<P>(std::move(f), std::move(f0), c);
  }

  static wrapped wrap_match(tree t, Choice c);
  static inline const uint64_t test_wrap_match = []() {
    wrapped w = wrap_match(
        tree::node(tree::node(tree::leaf(), UINT64_C(3), tree::leaf()),
                   UINT64_C(7), tree::leaf()),
        Choice::CLEFT);
    return w.unwrap(UINT64_C(0));
  }();
  /// TEST 3: Pair of closure and value, returned from if. Uses prod to wrap the
  /// closure.
  static std::pair<wrapped, uint64_t> pair_from_if(tree t, bool b);
  static inline const uint64_t test_pair_if = []() {
    std::pair<wrapped, uint64_t> p = pair_from_if(
        tree::node(tree::leaf(), UINT64_C(15), tree::leaf()), true);
    wrapped w = std::move(p.first);
    uint64_t v = std::move(p.second);
    return w.unwrap(v);
  }();
  /// TEST 4: Wrapped closure captured in a locally-constructed tree. The
  /// let-bound tree is stack-allocated.
  static wrapped wrap_local(uint64_t n, bool b);
  static inline const uint64_t test_wrap_local = []() {
    wrapped w = wrap_local(20, true);
    return w.unwrap(UINT64_C(5));
  }();
  /// TEST 5: Double use of unwrapped closure.
  static inline const uint64_t test_double_unwrap = []() {
    wrapped w =
        wrap_if(tree::node(tree::leaf(), UINT64_C(7), tree::leaf()), true);
    return w.unwrap(UINT64_C(1)) + w.unwrap(UINT64_C(2));
  }();
  /// TEST 6: Nested wrapped closure: wrapped inside a pair inside if.
  static wrapped nested_wrap(tree t, bool b1, bool b2);
  static inline const uint64_t test_nested_wrap = []() {
    wrapped w = nested_wrap(tree::node(tree::leaf(), UINT64_C(5), tree::leaf()),
                            true, false);
    return w.unwrap(UINT64_C(0));
  }();

  /// TEST 7: List of wrapped closures from if branches.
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

  static mylist<wrapped> wrap_list(tree t, bool b);
  static uint64_t sum_wrapped(const mylist<wrapped> &l, uint64_t x);
  static inline const uint64_t test_wrap_list = []() {
    mylist<wrapped> l =
        wrap_list(tree::node(tree::leaf(), UINT64_C(3), tree::leaf()), true);
    return sum_wrapped(l, 0);
  }();
};
