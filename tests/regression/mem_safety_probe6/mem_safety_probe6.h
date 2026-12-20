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

struct MemSafetyProbe6 {
  /// These tests probe closures that capture RECURSIVE self-reference fields
  /// from match bindings. In C++, these fields are unique_ptr. A lambda
  /// capturing a unique_ptr by `=` fails (non-copyable). A lambda capturing by
  /// `&` would dangle if returned. Crane must pre-copy or clone the field.
  ///
  /// NOTE: All functions use nat as FIRST argument to avoid methodification
  /// bugs with curried return types.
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

    /// TEST 3: Closure returned from match that applies a function to the tail
    /// — forces unique_ptr access and HOF.
    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    mylist<T1> mymap(F &&f) const {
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

    /// TEST 2: Closure from match that reconstructs using both a value field
    /// and a recursive field.
    mylist<A> head_and_tail(uint64_t, const A &, const A &) const {
      if (std::holds_alternative<Mynil>(this->v())) {
        return mylist<A>::mynil();
      }
      const auto &[x, xs] = std::get<Mycons>(this->v());
      return mylist<A>::mycons(x, crane::shared_child(xs));
    }

    /// TEST 1: Return a closure that uses the TAIL of the list. xs is a
    /// unique_ptr\<mylist\> field — the closure must clone it.
    uint64_t tail_adder(uint64_t, uint64_t n) const {
      if (std::holds_alternative<Mynil>(this->v())) {
        return n;
      }
      const auto &[_, xs] = std::get<Mycons>(this->v());
      return xs->length() + n;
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

  static inline const uint64_t test_tail_adder = []() {
    mylist<uint64_t> l = mylist<uint64_t>::of({1, 2, 3});
    return l.tail_adder(0, 100);
  }();
  static inline const uint64_t test_head_and_tail = []() {
    return []() {
      mylist<uint64_t> l = mylist<uint64_t>::mycons(
          10, mylist<uint64_t>::mycons(20, mylist<uint64_t>::mynil()));
      crane::fn<mylist<uint64_t>(uint64_t)> f =
          [&](uint64_t _x0) -> mylist<uint64_t> {
            return l.head_and_tail(0, UINT64_C(0), _x0);
          };
      mylist<uint64_t> l2 = f(UINT64_C(99));
      return l2.length();
    }();
  }();

  /// f reconstructs the list `10, 20`. length `10,20` = 2.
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

    /// TEST 4: Return a closure that captures BOTH subtrees of a tree. Both l
    /// and r are unique_ptr fields.
    tree both_subtrees(uint64_t, bool x) const {
      if (std::holds_alternative<Leaf>(this->v())) {
        return tree::leaf();
      }
      const auto &[l, _, r] = std::get<Node>(this->v());
      if (x) {
        return *l;
      }
      return *r;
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

  template <typename F>
  static mylist<uint64_t> tail_mapper(uint64_t, const mylist<uint64_t> &l,
                                      F &&x) {
    if (std::holds_alternative<mylist<uint64_t>::Mynil>(l.v())) {
      return mylist<uint64_t>::mynil();
    }
    const auto &[x0, xs] = std::get<mylist<uint64_t>::Mycons>(l.v());
    return mylist<uint64_t>::mycons(x0, xs->template mymap<uint64_t>(x));
  }

  static inline const uint64_t test_tail_mapper = []() {
    return []() {
      mylist<uint64_t> l = mylist<uint64_t>::of({1, 2, 3});
      crane::fn<mylist<uint64_t>(crane::fn<uint64_t(uint64_t)>)> f =
          [&](crane::fn<uint64_t(uint64_t)> _x0) -> mylist<uint64_t> {
            return tail_mapper(0, l, std::move(_x0));
          };
      mylist<uint64_t> l2 = f([](uint64_t n) { return n * 10; });
      return l2.length();
    }();
  }();
  static inline const uint64_t test_both_subtrees = []() {
    return []() {
      tree t = tree::node(tree::node(tree::leaf(), 10, tree::leaf()), 20,
                          tree::node(tree::leaf(), 30, tree::leaf()));
      crane::fn<tree(bool)> sel = [=, t = std::move(t)](bool _x0) -> tree {
        return t.both_subtrees(0, _x0);
      };
      return sel(true).tree_sum() + sel(false).tree_sum();
    }();
  }();
  /// TEST 5: Chain of closures each pre-computing from the tail.
  static mylist<crane::fn<uint64_t(uint64_t)>>
  build_chain(const mylist<uint64_t> &l);
  static uint64_t apply_chain(const mylist<crane::fn<uint64_t(uint64_t)>> &fns,
                              uint64_t x);
  static inline const uint64_t test_chain = []() {
    mylist<uint64_t> l = mylist<uint64_t>::of({10, 20, 30});
    mylist<crane::fn<uint64_t(uint64_t)>> fns = build_chain(l);
    return apply_chain(fns, 0);
  }();
  /// TEST 6: Closure captures tail, then tail is used again after the closure
  /// is created — tests double use.
  static uint64_t capture_and_reuse(uint64_t _x, const mylist<uint64_t> &l);
  static inline const uint64_t test_capture_reuse =
      capture_and_reuse(0, mylist<uint64_t>::of({5, 1, 2}));
};
