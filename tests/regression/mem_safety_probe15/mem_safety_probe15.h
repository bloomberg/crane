#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <type_traits>
#include <utility>
#include <variant>

struct MemSafetyProbe15 {
  /// Probe 15: Focused on finding RUNTIME memory safety bugs.
  ///
  /// Key attack vectors:
  /// 1. Flatten optimization: v_mut() + unique_ptr field moves in loopified
  /// Enter frames
  /// 2. Value-type tree where subtrees are read AFTER being potentially moved
  /// by the frame push
  /// 3. Closures that capture match bindings from owned matches
  /// 4. Deep trees with many unique_ptr indirections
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

    /// TEST 7: Two passes over the same tree. First pass collects values,
    /// second pass computes sums. Tests that the tree is not consumed by the
    /// first pass.
    uint64_t two_pass() const {
      mylist<uint64_t> vals = flatten(*this);
      return sum_list(vals) + sum_list(subtree_sums(*this));
    }

    /// TEST 4: Tree zipping — combine two trees into one.
    tree zip_trees(const tree &t2) const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
        const tree *t2;
      };

      struct _after_first_zip_trees {
        uint64_t v1;
        const tree *r1;
        uint64_t v2;
        const tree *r2;
      };

      struct _after_second_zip_trees {
        uint64_t v1;
        uint64_t v2;
        tree zip_trees_result;
      };

      using _frame =
          std::variant<_call, _after_first_zip_trees, _after_second_zip_trees>;
      tree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, &t2});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          const tree &t2 = *std::get<_call>(_popped).t2;
          auto [_self, _] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Leaf>(_self->v())) {
            _result = std::move(t2);
          } else {
            const auto &[l1, v1, r1] = std::get<Node>(_self->v());
            if (std::holds_alternative<Leaf>(t2.v())) {
              _result = *_self;
            } else {
              const auto &[l2, v2, r2] = std::get<Node>(t2.v());
              _stack.emplace_back(
                  _after_first_zip_trees{v1, r1.get(), v2, r2.get()});
              _stack.emplace_back(_call{l1.get(), l2.get()});
            }
          }
        } else if (std::holds_alternative<_after_first_zip_trees>(_popped)) {
          const tree &r2 = *std::get<_after_first_zip_trees>(_popped).r2;
          auto [v1, r1_ptr, v2, _] =
              std::move(std::get<_after_first_zip_trees>(_popped));
          _stack.pop_back();
          const tree &r1 = *r1_ptr;
          _stack.emplace_back(
              _after_second_zip_trees{v1, v2, std::move(_result)});
          _stack.emplace_back(_call{r1_ptr, &r2});
        } else {
          auto [v1, v2, zip_trees_result] =
              std::move(std::get<_after_second_zip_trees>(_popped));
          _stack.pop_back();
          _result = tree::node(std::move(zip_trees_result), v1 + v2,
                               std::move(_result));
        }
      }
      return _result;
    }

    /// TEST 3: Tree mirror that uses both subtrees.
    tree mirror() const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_mirror {
        const tree *l;
        uint64_t v;
      };

      struct _after_second_mirror {
        uint64_t v;
        tree mirror_result;
      };

      using _frame =
          std::variant<_call, _after_first_mirror, _after_second_mirror>;
      tree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Leaf>(_self->v())) {
            _result = tree::leaf();
          } else {
            const auto &[l, v, r] = std::get<Node>(_self->v());
            _stack.emplace_back(_after_first_mirror{l.get(), v});
            _stack.emplace_back(_call{r.get()});
          }
        } else if (std::holds_alternative<_after_first_mirror>(_popped)) {
          auto [l_ptr, v] = std::move(std::get<_after_first_mirror>(_popped));
          _stack.pop_back();
          const tree &l = *l_ptr;
          _stack.emplace_back(_after_second_mirror{v, std::move(_result)});
          _stack.emplace_back(_call{l_ptr});
        } else {
          auto [v, mirror_result] =
              std::move(std::get<_after_second_mirror>(_popped));
          _stack.pop_back();
          _result = tree::node(std::move(mirror_result), v, std::move(_result));
        }
      }
      return _result;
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

    /// TEST 8: Map over a list, transforming each element.
    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    mylist<T1> map_list(F &&f) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<mylist<T1>> _root{};
      std::shared_ptr<mylist<T1>> *_write = nullptr;
      const mylist<A> *cur = this;
      while (const auto *m = std::get_if<Mycons>(&cur->v())) {
        const auto &[x, xs] = *m;
        auto _cell = typename mylist<T1>::Mycons(f(x), nullptr);
        mylist<T1> &_node =
            _write ? *(*_write = std::make_shared<mylist<T1>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename mylist<T1>::Mycons>(_node.v_mut()).a1;
        cur = xs.get();
      }
      auto _value = mylist<T1>::mynil();
      (_write ? *(*_write = std::make_shared<mylist<T1>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
    }

    /// TEST 6: List reversal using accumulator. Tests owned parameter match
    /// optimization.
    mylist<A> rev_aux(mylist<A> acc) const {
      const mylist<A> *cur = this;
      mylist<A> cur_acc = std::move(acc);
      while (const auto *m = std::get_if<Mycons>(&cur->v())) {
        const auto &[x, xs] = *m;
        cur = xs.get();
        cur_acc = mylist<A>::mycons(x, std::move(cur_acc));
      }
      return cur_acc;
    }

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

    mylist<A> myapp(mylist<A> l2) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<mylist<A>> _root{};
      std::shared_ptr<mylist<A>> *_write = nullptr;
      const mylist<A> *cur = this;
      while (const auto *m = std::get_if<Mycons>(&cur->v())) {
        const auto &[x, xs] = *m;
        auto _cell = Mycons(x, nullptr);
        mylist<A> &_node =
            _write ? *(*_write = std::make_shared<mylist<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Mycons>(_node.v_mut()).a1;
        cur = xs.get();
      }
      auto _value = std::move(l2);
      (_write ? *(*_write = std::make_shared<mylist<A>>(std::move(_value)))
              : _root.emplace(std::move(_value)));
      return std::move(*_root);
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

  static uint64_t sum_list(const mylist<uint64_t> &l);
  /// TEST 1: Tree flattening where left subtree is used AFTER right subtree
  /// recursive call. In loopified code, the Enter frame for the right subtree
  /// may move the left subtree's pointer.
  static mylist<uint64_t> flatten(const tree &t);
  static inline const uint64_t test_flatten = []() {
    tree t =
        tree::node(tree::node(tree::node(tree::leaf(), 1, tree::leaf()), 2,
                              tree::node(tree::leaf(), 3, tree::leaf())),
                   4, tree::node(tree::node(tree::leaf(), 5, tree::leaf()), 6,
                                 tree::node(tree::leaf(), 7, tree::leaf())));
    return sum_list(flatten(t));
  }();
  /// TEST 2: Tree to list where each element is the sum of its subtree. Uses
  /// both subtrees for computation AND recursion.
  static mylist<uint64_t> subtree_sums(const tree &t);
  static inline const uint64_t test_subtree_sums = []() {
    tree t = tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                        tree::node(tree::leaf(), 11, tree::leaf()));
    return sum_list(subtree_sums(t));
  }();
  static inline const uint64_t test_mirror = []() {
    tree t = tree::node(
        tree::node(tree::leaf(), 1, tree::node(tree::leaf(), 2, tree::leaf())),
        3, tree::node(tree::leaf(), 4, tree::leaf()));
    return t.mirror().tree_sum();
  }();
  static inline const uint64_t test_zip = []() {
    tree t1 = tree::node(tree::node(tree::leaf(), 1, tree::leaf()), 10,
                         tree::node(tree::leaf(), 2, tree::leaf()));
    tree t2 = tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 20,
                         tree::node(tree::leaf(), 4, tree::leaf()));
    return t1.zip_trees(std::move(t2)).tree_sum();
  }();
  /// TEST 5: Deep left-spine tree. Stresses the frame stack depth.
  static tree left_spine(uint64_t n);
  static inline const uint64_t test_deep_spine = left_spine(100).tree_sum();
  static inline const uint64_t test_rev = []() {
    mylist<uint64_t> l = mylist<uint64_t>::of({1, 2, 3, 4});
    mylist<uint64_t> r = l.rev_aux(mylist<uint64_t>::mynil());
    return sum_list(r);
  }();
  static inline const uint64_t test_two_pass =
      tree::node(tree::node(tree::leaf(), 3, tree::leaf()), 7,
                 tree::node(tree::leaf(), 11, tree::leaf()))
          .two_pass();
  static inline const uint64_t test_map = []() {
    mylist<uint64_t> l = mylist<uint64_t>::of({10, 20, 30});
    mylist<uint64_t> l2 =
        l.template map_list<uint64_t>([](uint64_t x) { return x + 1; });
    return sum_list(l2);
  }();
  /// TEST 9: Build a large tree and verify all values are preserved.
  static tree make_tree(uint64_t n);
  static inline const uint64_t test_large_tree = make_tree(6).tree_sum();
};
