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

struct AccumClosureEscape {
  /// This test explores closure escape through ACCUMULATOR patterns, which are
  /// different from the direct-return-in-constructor pattern tested by the
  /// other wip tests.
  ///
  /// Key difference: closures are built up in an accumulator during recursion.
  /// Each recursive step adds a new closure to a list. The closures capture
  /// pattern variables from the current match scope, which may be references
  /// into shared_ptr nodes.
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

    mylist<A> mylist_append(mylist<A> l2) const {
      // Builds the result front to back: _write points at the empty tail the
      // next cell fills.
      std::optional<mylist<A>> _root{};
      std::shared_ptr<mylist<A>> *_write = nullptr;
      const mylist<A> *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<typename mylist<A>::Mynil>(_sv.v())) {
          auto _value = std::move(l2);
          (_write ? *(*_write = std::make_shared<mylist<A>>(std::move(_value)))
                  : _root.emplace(std::move(_value)));
          break;
        } else {
          const auto &[h, t] = std::get<typename mylist<A>::Mycons>(_sv.v());
          auto _cell = typename mylist<A>::Mycons(h, nullptr);
          mylist<A> &_node = _write ? *(*_write = std::make_shared<mylist<A>>(
                                            std::move(_cell)))
                                    : _root.emplace(std::move(_cell));
          _write = &std::get<typename mylist<A>::Mycons>(_node.v_mut()).a1;
          cur = t.get();
          continue;
        }
      }
      return std::move(*_root);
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

  /// A simple tree for supplying values.
  struct tree {
    // TYPES
    struct TLeaf {};

    struct TNode {
      std::shared_ptr<tree> a0;
      uint64_t a1;
      std::shared_ptr<tree> a2;
    };

    using variant_t = std::variant<TLeaf, TNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(TLeaf _v) : v_(_v) {}

    explicit tree(TNode _v) : v_(std::move(_v)) {}

    static tree tleaf() { return tree(TLeaf{}); }

    static tree tnode(crane::shared_child_slot<tree> a0, uint64_t a1,
                      crane::shared_child_slot<tree> a2) {
      return tree(TNode{a0.take(), a1, a2.take()});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<TLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<TNode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<TNode>(&_v)) {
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

    /// Build closures from TREE traversal: tree nodes become closures. Each
    /// closure captures pattern variables from tree match.
    mylist<crane::fn<uint64_t(uint64_t)>> tree_to_adders() const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tree_to_adders.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_to_adders {
        uint64_t v;
        const tree *r;
      };

      struct _after_second_tree_to_adders {
        uint64_t v;
        mylist<crane::fn<uint64_t(uint64_t)>> tree_to_adders_l_value;
      };

      using _frame = std::variant<_call, _after_first_tree_to_adders,
                                  _after_second_tree_to_adders>;
      mylist<crane::fn<uint64_t(uint64_t)>> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::TLeaf>(_sv.v())) {
            _result = mylist<crane::fn<uint64_t(uint64_t)>>::mynil();
          } else {
            const auto &[l, v, r] = std::get<tree::TNode>(_sv.v());
            const tree &l_value = *l;
            const tree &r_value = *r;
            _stack.emplace_back(_after_first_tree_to_adders{v, r.get()});
            _stack.emplace_back(_call{&l_value});
          }
        } else if (std::holds_alternative<_after_first_tree_to_adders>(_popped)) {
          auto [v, r_ptr] =
              std::move(std::get<_after_first_tree_to_adders>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          const tree &r_value = r;
          _stack.emplace_back(
              _after_second_tree_to_adders{v, std::move(_result)});
          _stack.emplace_back(_call{&r_value});
        } else {
          auto [v, tree_to_adders_l_value] =
              std::move(std::get<_after_second_tree_to_adders>(_popped));
          _stack.pop_back();
          _result = mylist<crane::fn<uint64_t(uint64_t)>>::mycons(
              [=](uint64_t x) { return v + x; },
              tree_to_adders_l_value.mylist_append(std::move(_result)));
        }
      }
      return _result;
    }

    mylist<uint64_t> tree_to_list() const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tree_to_list.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_to_list {
        uint64_t v;
        const tree *r;
      };

      struct _after_second_tree_to_list {
        uint64_t v;
        mylist<uint64_t> tree_to_list_result;
      };

      using _frame = std::variant<_call, _after_first_tree_to_list,
                                  _after_second_tree_to_list>;
      mylist<uint64_t> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::TLeaf>(_sv.v())) {
            _result = mylist<uint64_t>::mynil();
          } else {
            const auto &[l, v, r] = std::get<tree::TNode>(_sv.v());
            _stack.emplace_back(_after_first_tree_to_list{v, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_to_list>(_popped)) {
          auto [v, r_ptr] =
              std::move(std::get<_after_first_tree_to_list>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_tree_to_list{v,
                                                         std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [v, tree_to_list_result] =
              std::move(std::get<_after_second_tree_to_list>(_popped));
          _stack.pop_back();
          _result = mylist<uint64_t>::mycons(
              v, tree_to_list_result.mylist_append(std::move(_result)));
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
          if (std::holds_alternative<tree::TLeaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[t0, n, t1] = std::get<tree::TNode>(_sv.v());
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

  /// Fold-left that builds a closure from each element.
  ///
  /// SIMPLE LAMBDA VERSION: Each closure `fun x => h + x` captures `h` from the
  /// pattern match. These are simple lambdas, so they should capture by `=`.
  static mylist<crane::fn<uint64_t(uint64_t)>>
  build_adders(const mylist<uint64_t> &l,
               mylist<crane::fn<uint64_t(uint64_t)>> acc);
  /// Apply first closure from the list.
  static uint64_t apply_first(const mylist<crane::fn<uint64_t(uint64_t)>> &fns,
                              uint64_t x);
  /// Apply all closures and sum.
  static uint64_t
  apply_all_sum(const mylist<crane::fn<uint64_t(uint64_t)>> &fns, uint64_t x);
  /// test1: build_adders `10, 20, 30` [] = `30+_, 20+_, 10+_` (reversed)
  /// apply_first result 5 = 30 + 5 = 35
  static inline const uint64_t test1 = []() {
    mylist<crane::fn<uint64_t(uint64_t)>> fns = build_adders(
        mylist<uint64_t>::mycons(
            UINT64_C(10),
            mylist<uint64_t>::mycons(
                UINT64_C(20), mylist<uint64_t>::mycons(
                                  UINT64_C(30), mylist<uint64_t>::mynil()))),
        mylist<crane::fn<uint64_t(uint64_t)>>::mynil());
    return apply_first(fns, 5);
  }();
  /// test2: apply all closures: (30+5) + (20+5) + (10+5) = 35+25+15 = 75
  static inline const uint64_t test2 = []() {
    mylist<crane::fn<uint64_t(uint64_t)>> fns = build_adders(
        mylist<uint64_t>::mycons(
            UINT64_C(10),
            mylist<uint64_t>::mycons(
                UINT64_C(20), mylist<uint64_t>::mycons(
                                  UINT64_C(30), mylist<uint64_t>::mynil()))),
        mylist<crane::fn<uint64_t(uint64_t)>>::mynil());
    return apply_all_sum(fns, 5);
  }();
  /// COMPOSE CLOSURES: Each step builds a composed function. This creates
  /// closures that capture OTHER closures.
  static uint64_t compose_from_list(const mylist<uint64_t> &l,
                                    const crane::fn<uint64_t(uint64_t)> &acc,
                                    uint64_t x);
  /// test3: compose_from_list `10, 20, 30` id = fun x =\> id (10 + (20 + (30 +
  /// x))) = fun x =\> 60 + x test3 = 60 + 7 = 67
  static inline const uint64_t test3 =
      compose_from_list(
          mylist<uint64_t>::mycons(
              UINT64_C(10),
              mylist<uint64_t>::mycons(
                  UINT64_C(20), mylist<uint64_t>::mycons(
                                    UINT64_C(30), mylist<uint64_t>::mynil()))),
          [](uint64_t x) { return x; },
          7);
  /// test4: Tree (Node (Node Leaf 10 Leaf) 20 (Node Leaf 30 Leaf)) Closures:
  /// `20+_, 10+_, 30+_` apply_all_sum with 5: (20+5) + (10+5) + (30+5) =
  /// 25+15+35 = 75
  static inline const uint64_t test4 = []() {
    tree t = tree::tnode(
        tree::tnode(tree::tleaf(), UINT64_C(10), tree::tleaf()), UINT64_C(20),
        tree::tnode(tree::tleaf(), UINT64_C(30), tree::tleaf()));
    return apply_all_sum(t.tree_to_adders(), 5);
  }();
  /// Store a closure and then clobber the stack before using it.
  static inline const uint64_t test5 = []() {
    tree t =
        tree::tnode(tree::tnode(tree::tleaf(), UINT64_C(42), tree::tleaf()),
                    UINT64_C(100), tree::tleaf());
    mylist<crane::fn<uint64_t(uint64_t)>> fns = t.tree_to_adders();
    return apply_first(fns, 0);
  }();
};
