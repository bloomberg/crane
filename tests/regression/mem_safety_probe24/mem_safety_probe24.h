#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct MemSafetyProbe24 {
  /// Probe 24: Complex value-type interactions.
  ///
  /// Attack vectors:
  /// 1. Use-after-move in pair/constructor arguments: if Crane generates
  /// std::move(t) alongside t.field in the same expression
  /// 2. Rose-tree with list children: complex ownership when flattening nested
  /// value types
  /// 3. Multi-use of owned variable in constructor calls: t used in both
  /// constructor position AND field-access position
  /// 4. Value-type stored in option/pair then accessed through projection —
  /// tests whether projections access moved-from data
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

    /// TEST 6: Store a tree AND its sum in a pair, then transform both. Tests
    /// that clone is independent of original.
    uint64_t clone_and_transform() const {
      std::pair<tree, uint64_t> p = std::make_pair(*this, this->tree_sum());
      tree t2 = std::move(p.first);
      uint64_t s = std::move(p.second);
      tree t3 = t2.map_tree([=](uint64_t n) { return n + s; });
      return t3.tree_sum();
    }

    /// TEST 5: Nested value type — list of trees stored in a tree-like
    /// structure. Tests clone correctness and ownership for nested types.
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

    /// TEST 4: Recursive function where result uses BOTH t (for return) and t's
    /// children (through recursive calls) — not loopified because return type
    /// is pair. Tests use-after-move in make_pair.
    std::pair<tree, uint64_t> tag_tree() const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tag_tree.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tag_tree {
        const tree *_self;
        uint64_t v;
        const tree *r;
      };

      struct _after_second_tag_tree {
        const tree *_self;
        uint64_t v;
        std::pair<tree, uint64_t> tag_tree_result;
      };

      using _frame =
          std::variant<_call, _after_first_tag_tree, _after_second_tag_tree>;
      std::pair<tree, uint64_t> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = std::make_pair(tree::leaf(), UINT64_C(0));
          } else {
            const auto &[l, v, r] = std::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_tag_tree{_self, v, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_tag_tree>(_popped)) {
          auto [_self, v, r_ptr] =
              std::move(std::get<_after_first_tag_tree>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(
              _after_second_tag_tree{_self, v, std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [_self, v, pl] =
              std::move(std::get<_after_second_tag_tree>(_popped));
          _stack.pop_back();
          std::pair<tree, uint64_t> pr = std::move(_result);
          _result = std::make_pair(*_self, v + pl.second + pr.second);
        }
      }
      return _result;
    }

    /// TEST 3: Triple use of t in one expression.
    std::pair<std::pair<tree, tree>, uint64_t> triple_use() const {
      return std::make_pair(std::make_pair(*this, *this), this->tree_sum());
    }

    /// TEST 2: Pair where BOTH elements use t, one as value and one through a
    /// function.
    std::pair<tree, uint64_t> pair_self() const {
      return std::make_pair(*this, this->tree_sum());
    }

    /// TEST 1: Variable used as BOTH whole value AND for field access in the
    /// same constructor. In C++, tree::node(t, tree_sum(t), Leaf) where t must
    /// be cloned and tree_sum accesses t's children.
    tree self_annotate() const {
      return tree::node(crane::shared_child(this), this->tree_sum(),
                        tree::leaf());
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

    mylist<A> app(mylist<A> l2) const {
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
          const auto &[x, xs] = std::get<typename mylist<A>::Mycons>(_sv.v());
          auto _cell = typename mylist<A>::Mycons(x, nullptr);
          mylist<A> &_node = _write ? *(*_write = std::make_shared<mylist<A>>(
                                            std::move(_cell)))
                                    : _root.emplace(std::move(_cell));
          _write = &std::get<typename mylist<A>::Mycons>(_node.v_mut()).a1;
          cur = xs.get();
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

  static uint64_t sum_list(const mylist<uint64_t> &l);
  static inline const uint64_t test_self_annotate =
      tree::node(tree::leaf(), UINT64_C(5),
                 tree::leaf())
          .self_annotate().tree_sum();
  static inline const uint64_t test_pair_self = []() {
    std::pair<tree, uint64_t> p =
        tree::node(tree::node(tree::leaf(), UINT64_C(3), tree::leaf()),
                   UINT64_C(7),
                   tree::node(tree::leaf(), UINT64_C(11),
                              tree::leaf()))
            .pair_self();
    return std::move(p.first).tree_sum() + p.second;
  }();
  static inline const uint64_t test_triple_use = []() {
    std::pair<std::pair<tree, tree>, uint64_t> p =
        tree::node(tree::leaf(), UINT64_C(5), tree::leaf()).triple_use();
    return p.first.first.tree_sum() + p.first.second.tree_sum() + p.second;
  }();
  static inline const uint64_t test_tag_tree = []() {
    std::pair<tree, uint64_t> p =
        tree::node(tree::node(tree::leaf(), UINT64_C(2), tree::leaf()),
                   UINT64_C(5),
                   tree::node(tree::leaf(), UINT64_C(8),
                              tree::leaf()))
            .tag_tree();
    return std::move(p.first).tree_sum() + p.second;
  }();
  static mylist<uint64_t> tree_to_list(const tree &t);
  static inline const uint64_t test_nested_ops = []() {
    tree t = tree::node(tree::node(tree::leaf(), UINT64_C(3), tree::leaf()),
                        UINT64_C(7),
                        tree::node(tree::leaf(), UINT64_C(11), tree::leaf()));
    tree doubled = t.map_tree([](uint64_t n) { return n * 2; });
    mylist<uint64_t> flat = tree_to_list(doubled);
    return sum_list(flat) + t.tree_sum();
  }();
  static inline const uint64_t test_clone_and_transform =
      tree::node(tree::node(tree::leaf(), UINT64_C(1), tree::leaf()),
                 UINT64_C(2),
                 tree::node(tree::leaf(), UINT64_C(3),
                            tree::leaf()))
          .clone_and_transform();
  /// TEST 7: Build a tree from a list, using accumulated state. Tests
  /// interaction between list recursion and tree construction.
  static tree list_to_tree(const mylist<uint64_t> &l, tree acc);
  static inline const uint64_t test_list_to_tree =
      list_to_tree(
          mylist<uint64_t>::mycons(
              UINT64_C(1),
              mylist<uint64_t>::mycons(
                  UINT64_C(2), mylist<uint64_t>::mycons(
                                   UINT64_C(3), mylist<uint64_t>::mynil()))),
          tree::leaf())
          .tree_sum();
  /// TEST 8: Zip two trees, producing a list of pairs. Both trees are
  /// destructured simultaneously.
  static mylist<std::pair<uint64_t, uint64_t>> zip_trees(const tree &t1,
                                                         const tree &t2);
  static inline const uint64_t test_zip_trees = sum_list([]() {
    mylist<std::pair<uint64_t, uint64_t>> pairs = zip_trees(
        tree::node(tree::node(tree::leaf(), UINT64_C(1), tree::leaf()),
                   UINT64_C(2),
                   tree::node(tree::leaf(), UINT64_C(3), tree::leaf())),
        tree::node(tree::node(tree::leaf(), UINT64_C(10), tree::leaf()),
                   UINT64_C(20),
                   tree::node(tree::leaf(), UINT64_C(30), tree::leaf())));
    crane::fn<uint64_t(std::pair<uint64_t, uint64_t>)> add_pair =
        [](std::pair<uint64_t, uint64_t> p) { return p.first + p.second; };
    if (std::holds_alternative<mylist<std::pair<uint64_t, uint64_t>>::Mynil>(
            pairs.v_mut())) {
      return mylist<uint64_t>::mycons(UINT64_C(0), mylist<uint64_t>::mynil());
    } else {
      auto &[p1, rest] = std::get<mylist<std::pair<uint64_t,
                                                   uint64_t>>::Mycons>(
          pairs.v_mut());
      auto &&_sv0 = *rest;
      if (std::holds_alternative<mylist<std::pair<uint64_t, uint64_t>>::Mynil>(
              _sv0.v())) {
        return mylist<uint64_t>::mycons(add_pair(std::move(p1)),
                                        mylist<uint64_t>::mynil());
      } else {
        const auto &[p2, rest2] =
            std::get<mylist<std::pair<uint64_t, uint64_t>>::Mycons>(_sv0.v());
        auto &&_sv1 = *rest2;
        if (std::holds_alternative<mylist<std::pair<uint64_t,
                                                    uint64_t>>::Mynil>(_sv1.v())) {
          return mylist<uint64_t>::mycons(
              add_pair(std::move(p1)),
              mylist<uint64_t>::mycons(add_pair(p2),
                                       mylist<uint64_t>::mynil()));
        } else {
          const auto &[p3, _] =
              std::get<mylist<std::pair<uint64_t, uint64_t>>::Mycons>(_sv1.v());
          return mylist<uint64_t>::mycons(
              add_pair(std::move(p1)),
              mylist<uint64_t>::mycons(
                  add_pair(p2), mylist<uint64_t>::mycons(
                                    add_pair(p3), mylist<uint64_t>::mynil())));
        }
      }
    }
  }());
};
