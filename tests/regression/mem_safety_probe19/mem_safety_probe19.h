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

struct MemSafetyProbe19 {
  /// Probe 19: return_captures_by_value gap.
  ///
  /// Attack vector: return_captures_by_value (translation.ml:1220-1227) only
  /// processes top-level Sreturn statements. When a function's body is an Sif
  /// or Smatch (from if/match in Rocq), the outer List.map matches `s -> s` and
  /// passes through unchanged, leaving `&` lambdas inside branches unconverted
  /// to `=`. This means closures returned from inside if/match branches capture
  /// local variables by reference, creating dangling references after the
  /// function returns.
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

    /// TEST 7: Nested match returning closures at multiple levels.
    uint64_t nested_match_fn(bool b1, bool b2, uint64_t n) const {
      if (b1) {
        if (b2) {
          return this->tree_sum() + n;
        }
        return this->tree_sum() + this->tree_sum() + n;
      }
      return n;
    }

    /// TEST 1: Return closure from if-branch. The if becomes a top-level Sif in
    /// the function body. return_captures_by_value won't recurse into it.
    uint64_t choose_fn(bool b, uint64_t n) const {
      if (b) {
        return this->tree_sum() + n;
      }
      return n;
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

  static inline const uint64_t test_choose =
      tree::node(tree::leaf(), 42, tree::leaf()).choose_fn(true, 0);

  /// TEST 2: Return closure from match on option. The match becomes a top-level
  /// Smatch.
  template <typename A> struct myopt {
    // TYPES
    struct Mynone {};

    struct Mysome {
      A a0;
    };

    using variant_t = std::variant<Mynone, Mysome>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    myopt() {}

    explicit myopt(Mynone _v) : v_(_v) {}

    explicit myopt(Mysome _v) : v_(std::move(_v)) {}

    static myopt<A> mynone() { return myopt<A>(Mynone{}); }

    static myopt<A> mysome(A a0) { return myopt<A>(Mysome{std::move(a0)}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename T1, typename F>
    T1 myopt_rec(T1 mynone0, F &&mysome0) const {
      return this->template myopt_rect<T1>(std::move(mynone0), mysome0);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    T1 myopt_rect(T1 mynone0, F &&mysome0) const {
      if (std::holds_alternative<Mynone>(this->v())) {
        return mynone0;
      }
      const auto &[a] = std::get<Mysome>(this->v());
      return mysome0(a);
    }
  };

  static uint64_t option_fn(const tree &t, const myopt<uint64_t> &o,
                            uint64_t n);
  static inline const uint64_t test_option_fn =
      option_fn(tree::node(tree::leaf(), 10, tree::leaf()),
                myopt<uint64_t>::mysome(5), 3);
  /// TEST 3: Return closure from match on custom 3-constructor type.
  enum class Choice { CLEFT, CRIGHT, CBOTH };

  template <typename P>
  static P choice_rect(P cLeft, P cRight, P cBoth, Choice c) {
    switch (c) {
    case Choice::CLEFT: {
      return cLeft;
    }
    case Choice::CRIGHT: {
      return cRight;
    }
    case Choice::CBOTH: {
      return cBoth;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P>
  static P choice_rec(P cLeft, P cRight, P cBoth, Choice c) {
    return choice_rect<P>(std::move(cLeft), std::move(cRight), std::move(cBoth),
                          c);
  }

  static uint64_t choice_fn(const tree &t, Choice c, uint64_t n);
  static inline const uint64_t test_choice_left = choice_fn(
      tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7, tree::leaf()),
      Choice::CLEFT, 0);
  /// tree_sum = 3 + 7 = 10. f(0) = 10.
  static inline const uint64_t test_choice_both =
      choice_fn(tree::node(tree::leaf(), 5, tree::leaf()), Choice::CBOTH, 1);
  /// TEST 4: Closure returned from if, capturing a locally-built tree. The
  /// let-bound tree is on the stack. If the returned lambda captures by `&`, it
  /// holds a reference to the dead stack frame.
  static uint64_t make_adder(uint64_t n, bool b, uint64_t x);
  static inline const uint64_t test_make_adder = make_adder(20, true, 5);
  /// TEST 5: Double use of returned closure. Ensures the closure is a real
  /// std::function, not inlined.
  static inline const uint64_t test_double_use = []() {
    return []() {
      crane::fn<uint64_t(uint64_t)> f = []() {
        auto _pa0 = tree::node(tree::leaf(), 7, tree::leaf());
        return [=](uint64_t _x0) -> uint64_t {
          return _pa0.choose_fn(true, _x0);
        };
      }();
      return f(UINT64_C(1)) + f(UINT64_C(2));
    }();
  }();

  /// TEST 6: Pass returned closure to a higher-order function.
  template <typename F>
    requires std::is_invocable_r_v<uint64_t, F &, uint64_t &>
  static uint64_t apply_to(F &&f, uint64_t x) {
    return f(x);
  }

  static inline const uint64_t test_pass_closure = []() {
    return []() {
      crane::fn<uint64_t(uint64_t)> f = []() {
        auto _pa0 = tree::node(tree::leaf(), 15, tree::leaf());
        return [=](uint64_t _x0) -> uint64_t {
          return _pa0.choose_fn(true, _x0);
        };
      }();
      return apply_to(std::move(f), 10);
    }();
  }();
  static inline const uint64_t test_nested_match =
      tree::node(tree::leaf(), 4, tree::leaf()).nested_match_fn(true, true, 0);
  /// f(0) = 4.
  static inline const uint64_t test_nested_match2 =
      tree::node(tree::leaf(), 4, tree::leaf()).nested_match_fn(true, false, 0);
  /// TEST 8: Closure from match, used across let-bindings. Maximum distance
  /// between closure creation and use.
  static inline const uint64_t test_delayed_use = []() {
    crane::fn<uint64_t(uint64_t)> f = [](uint64_t _x0) -> uint64_t {
      return choice_fn(tree::node(tree::node(tree::leaf(), 1, tree::leaf()), 2,
                                  tree::node(tree::leaf(), 3, tree::leaf())),
                       Choice::CLEFT, _x0);
    };
    uint64_t a = 100;
    uint64_t b = a + 200;
    uint64_t c = b + 300;
    return f(c);
  }();
};
