#pragma once
/// @file

#include "crane_fn.h"
#include "lazy.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }
};

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: the generated program as shrunk by ephyra (hand reduction
/// lost the trigger).
///
/// `g1` recurses on a tree; its `Node` branch calls a local fixpoint whose base
/// case and initial accumulator both call `g1` on the left subtree. The
/// explicit-stack frames read `acc29`, declared only as a member of
/// `_after_g1_in_Nil`: "use of undeclared identifier 'acc29'". The frame kept
/// the local `_x2` a pattern bound at `acc29`'s level in the branch the
/// continuation ran in; it now keeps the local bound at the site the recursion
/// plan names (as `loopify_rematch_frame_binder`).

template <typename I, typename A>
concept Sz = requires {
  { I::sz(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};

struct FrameBinderLocalFixAcc {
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

    int64_t g1(bool _x, int64_t a2) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of g1.
      struct _call {
        const tree *_self;
        bool _x;
        int64_t a2;
      };

      struct _after_g1 {
        int64_t acc29;
      };

      struct _after_g1_in_Nil {
        int64_t acc29;
      };

      struct _after_first_g1 {
        const tree *tl4;
        List<uint64_t> l28;
      };

      struct _after_second_g1 {
        int64_t g1_result;
      };

      using _frame = std::variant<_call, _after_g1, _after_g1_in_Nil,
                                  _after_first_g1, _after_second_g1>;
      int64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, _x, a2});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, _x, a2] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[tl4, _, _] = std::get<tree::Node>(_sv.v());
            List<uint64_t> l28 = List<uint64_t>::nil();
            int64_t acc29;
            if (a2 == 0) {
              acc29 = 0;
              if (std::holds_alternative<List<uint64_t>::Nil>(l28.v_mut())) {
                _stack.emplace_back(_after_g1{acc29});
                _stack.emplace_back(_call{tl4.get(), true, INT64_C(0)});
              } else {
                _result = 0;
              }
            } else if (a2 > 0) {
              acc29 = 0;
              if (std::holds_alternative<List<uint64_t>::Nil>(l28.v_mut())) {
                _stack.emplace_back(_after_g1_in_Nil{acc29});
                _stack.emplace_back(_call{tl4.get(), true, INT64_C(0)});
              } else {
                _result = 0;
              }
            } else {
              _stack.emplace_back(_after_first_g1{tl4.get(), std::move(l28)});
              _stack.emplace_back(_call{tl4.get(), true, INT64_C(0)});
            }
          }
        } else if (std::holds_alternative<_after_g1>(_popped)) {
          auto [acc29] = std::move(std::get<_after_g1>(_popped));
          _stack.pop_back();
          _result = std::min(_result, acc29);
        } else if (std::holds_alternative<_after_g1_in_Nil>(_popped)) {
          auto [acc29] = std::move(std::get<_after_g1_in_Nil>(_popped));
          _stack.pop_back();
          _result = std::min(_result, acc29);
        } else if (std::holds_alternative<_after_first_g1>(_popped)) {
          auto [tl4_ptr, l28] = std::move(std::get<_after_first_g1>(_popped));
          _stack.pop_back();
          const tree &tl4 = *tl4_ptr;
          auto acc29 = _result;
          if (std::holds_alternative<List<uint64_t>::Nil>(l28.v_mut())) {
            _stack.emplace_back(_after_second_g1{acc29});
            _stack.emplace_back(_call{tl4_ptr, true, INT64_C(0)});
          } else {
            _result = 0;
          }
        } else {
          auto [acc29] = std::move(std::get<_after_second_g1>(_popped));
          _stack.pop_back();
          _result = std::min(_result, acc29);
        }
      }
      return _result;
    }

    tree tins(uint64_t n) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tins.
      struct _call {
        const tree *_self;
      };

      struct _after_tins {
        uint64_t v;
        std::shared_ptr<tree> r;
      };

      struct _after_tins_in_false {
        std::shared_ptr<tree> l;
        uint64_t v;
      };

      using _frame = std::variant<_call, _after_tins, _after_tins_in_false>;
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
            _result = tree::node(tree::leaf(), n, tree::leaf());
          } else {
            const auto &[l, v, r] = std::get<tree::Node>(_sv.v());
            if (n < v) {
              _stack.emplace_back(_after_tins{v, r});
              _stack.emplace_back(_call{l.get()});
            } else {
              _stack.emplace_back(_after_tins_in_false{l, v});
              _stack.emplace_back(_call{r.get()});
            }
          }
        } else if (std::holds_alternative<_after_tins>(_popped)) {
          auto [v, r] = std::move(std::get<_after_tins>(_popped));
          _stack.pop_back();
          _result = tree::node(std::move(_result), v, crane::shared_child(r));
        } else {
          auto [l, v] = std::move(std::get<_after_tins_in_false>(_popped));
          _stack.pop_back();
          _result = tree::node(crane::shared_child(l), v, std::move(_result));
        }
      }
      return _result;
    }

    uint64_t tree_obs() const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tree_obs.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_obs {
        uint64_t v;
        const tree *r;
      };

      struct _after_second_tree_obs {
        uint64_t v;
        uint64_t tree_obs_result;
      };

      using _frame =
          std::variant<_call, _after_first_tree_obs, _after_second_tree_obs>;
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
            _result = 1;
          } else {
            const auto &[l, v, r] = std::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_tree_obs{v, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_obs>(_popped)) {
          auto [v, r_ptr] = std::move(std::get<_after_first_tree_obs>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_tree_obs{v, _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [v, tree_obs_result] =
              std::move(std::get<_after_second_tree_obs>(_popped));
          _stack.pop_back();
          auto _once1 = tree_obs_result * UINT64_C(7) + v + _result * 3;
          _result = _once1 % UINT64_C(10007);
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

  struct pt {
    uint64_t px;
    bool py;
  };

  struct sz_nat {
    constexpr static uint64_t sz(uint64_t n) { return n; }
  };

  static_assert(Sz<sz_nat, uint64_t>);

  struct sz_bool {
    constexpr static uint64_t sz(bool b) {
      if (b) {
        return 1;
      }
      return 0;
    }
  };

  static_assert(Sz<sz_bool, bool>);

  struct sz_tree {
    static uint64_t sz(tree a0) { return a0.tree_obs(); }
  };

  static_assert(Sz<sz_tree, tree>);

  template <typename SzI, typename T1>
    requires Sz<SzI, T1>
  struct sz_list {
    static uint64_t sz(List<T1> l) {
      return l.template fold_left<uint64_t>(
          [=](uint64_t a, const T1 &x) {
            auto _once1 = a + SzI::sz(x);
            return _once1 % UINT64_C(10007);
          },
          UINT64_C(0));
    }
  };

  template <typename SzI, typename SzI0, typename T1, typename T2>
    requires Sz<SzI, T1> && Sz<SzI0, T2>
  struct sz_pair {
    static uint64_t sz(std::pair<T1, T2> p) {
      auto _once1 = SzI::sz(std::move(p.first)) * UINT64_C(3) +
                    SzI0::sz(std::move(p.second));
      return _once1 % UINT64_C(10007);
    }
  };

  template <typename A> struct ptree {
    // TYPES
    struct PLeaf {};

    struct PNode {
      std::shared_ptr<ptree<A>> a0;
      A a1;
      std::shared_ptr<ptree<A>> a2;
    };

    using variant_t = std::variant<PLeaf, PNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ptree() {}

    explicit ptree(PLeaf _v) : v_(_v) {}

    explicit ptree(PNode _v) : v_(std::move(_v)) {}

    static ptree<A> pleaf() { return ptree<A>(PLeaf{}); }

    static ptree<A> pnode(crane::shared_child_slot<ptree<A>> a0, A a1,
                          crane::shared_child_slot<ptree<A>> a2) {
      return ptree<A>(PNode{a0.take(), std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~ptree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<PLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<PNode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ptree<A>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<PNode>(&_v)) {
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

    ptree(const ptree &) = default;
    ptree &operator=(const ptree &) = default;
    ptree(ptree &&) = default;
    ptree &operator=(ptree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t psize() const {
      const ptree<A> *_self = this;

      // Explicit stack for the non-tail recursion of psize.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_psize {
        const ptree<A> *r;
      };

      struct _after_second_psize {
        uint64_t psize_result;
      };

      using _frame =
          std::variant<_call, _after_first_psize, _after_second_psize>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[l, _, r] = std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(_after_first_psize{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_psize>(_popped)) {
          auto [r_ptr] = std::move(std::get<_after_first_psize>(_popped));
          _stack.pop_back();
          const ptree<A> &r = *r_ptr;
          _stack.emplace_back(_after_second_psize{_result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [psize_result] =
              std::move(std::get<_after_second_psize>(_popped));
          _stack.pop_back();
          _result = psize_result + _result + 1;
        }
      }
      return _result;
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, T1 &&, A &>
    T1 pfold(F0 &&f, T1 acc) const {
      const ptree<A> *_self = this;

      // Explicit stack for the non-tail recursion of pfold.
      struct _call {
        const ptree<A> *_self;
        T1 acc;
      };

      struct _after_first_pfold {
        A x;
        const ptree<A> *r;
      };

      using _frame = std::variant<_call, _after_first_pfold>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, std::move(acc)});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, acc] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = std::move(acc);
          } else {
            const auto &[l, x, r] = std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(_after_first_pfold{x, r.get()});
            _stack.emplace_back(_call{l.get(), std::move(acc)});
          }
        } else {
          auto [x, r_ptr] = std::move(std::get<_after_first_pfold>(_popped));
          _stack.pop_back();
          const ptree<A> &r = *r_ptr;
          _stack.emplace_back(_call{r_ptr, f(std::move(_result), x)});
        }
      }
      return _result;
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, A &>
    ptree<T1> pmap(F0 &&f) const {
      const ptree<A> *_self = this;

      // Explicit stack for the non-tail recursion of pmap.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_pmap {
        A x;
        const ptree<A> *r;
      };

      struct _after_second_pmap {
        A x;
        ptree<T1> pmap_result;
      };

      using _frame = std::variant<_call, _after_first_pmap, _after_second_pmap>;
      ptree<T1> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = ptree<T1>::pleaf();
          } else {
            const auto &[l, x, r] = std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(_after_first_pmap{x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_pmap>(_popped)) {
          auto [x, r_ptr] = std::move(std::get<_after_first_pmap>(_popped));
          _stack.pop_back();
          const ptree<A> &r = *r_ptr;
          _stack.emplace_back(
              _after_second_pmap{std::move(x), std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, pmap_result] =
              std::move(std::get<_after_second_pmap>(_popped));
          _stack.pop_back();
          _result = ptree<T1>::pnode(std::move(pmap_result), f(x),
                                     std::move(_result));
        }
      }
      return _result;
    }

    template <typename T1, typename F1> T1 ptree_rec(T1 f, F1 &&f0) const {
      return this->template ptree_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 ptree_rect(T1 f, F1 &&f0) const {
      const ptree<A> *_self = this;

      // Explicit stack for the non-tail recursion of ptree_rect.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A y;
        const ptree<A> *p1;
      };

      struct _after_second_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A y;
        const ptree<A> *p1;
        T1 ptree_rect_result;
      };

      using _frame = std::variant<_call, _after_first_ptree_rect,
                                  _after_second_ptree_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[p0, y, p1] =
                std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(_after_first_ptree_rect{p0, y, p1.get()});
            _stack.emplace_back(_call{p0.get()});
          }
        } else if (std::holds_alternative<_after_first_ptree_rect>(_popped)) {
          auto [p0, y, p1_ptr] =
              std::move(std::get<_after_first_ptree_rect>(_popped));
          _stack.pop_back();
          const ptree<A> &p1 = *p1_ptr;
          _stack.emplace_back(_after_second_ptree_rect{
              std::move(p0), std::move(y), &p1, std::move(_result)});
          _stack.emplace_back(_call{p1_ptr});
        } else {
          auto [p0, y, p1_ptr, ptree_rect_result] =
              std::move(std::get<_after_second_ptree_rect>(_popped));
          _stack.pop_back();
          const ptree<A> &p1 = *p1_ptr;
          _result =
              f0(*p0, std::move(ptree_rect_result), y, p1, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct stream {
    // TYPES
    template <typename CraneS0 = stream> struct SCons_ {
      uint64_t a0;
      CraneS0 a1;
    };

    using SCons = SCons_<>;
    using variant_t = std::variant<SCons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    stream() {}

    explicit stream(SCons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit stream(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static stream scons(uint64_t a0, stream a1) {
      return stream(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, a0, std::move(a1)));
    }

    explicit stream(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static stream lazy_(F &&thunk) {
      return stream(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  static stream sconst(uint64_t n);
  static stream sfrom(uint64_t n);
  static stream smap(const crane::fn<uint64_t(uint64_t)> &f, const stream &s);
  static List<uint64_t> stake(uint64_t k, const stream &s);
  static uint64_t shd(const stream &s);
  static stream stl(const stream &s);
  static constexpr uint64_t t_1 = 0;
};
