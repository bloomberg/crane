#pragma once
/// @file
/// Found by Ephyra (round 22, first in the BDE flavour; the std flavour failed
/// the same way). A tree recursion whose `Node` case runs a local fixpoint over
/// a list of two primitive strings, passing the recursive call `g2 l` both as
/// the initial accumulator and in its step, with a second (unused) inductive
/// `ptree` in the module. Expected: extracts; `result = true`.
///
/// Fixed: under `CRANE_CHECK_IR` the frame plan check reported "a continuation
/// binds again a local the recursion plan neither keeps nor finds recomputable"
/// for the closure `go`. The recursion plan lists `go` as recomputable from
/// `l`, which the frame keeps, and the continuation rebinds it after restoring
/// `l`; the check only accepted recomputation from parameters no turn changes.
/// It now accepts what the frame keeps.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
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
};

struct FramePlanRebind {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree> l;
      uint64_t x;
      std::shared_ptr<tree> r;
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

    static tree node(crane::shared_child_slot<tree> l, uint64_t x,
                     crane::shared_child_slot<tree> r) {
      return tree(Node{l.take(), x, r.take()});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->l && _alt->l.use_count() == 1) ||
              (_alt->r && _alt->r.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            _stack.push_back(std::move(_alt->l));
          }
          if (_alt->r && _alt->r.use_count() == 1) {
            _stack.push_back(std::move(_alt->r));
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

    bool g2() const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_g2 {
        std::shared_ptr<tree> l;
      };

      using _frame = std::variant<_call, _after_g2>;
      bool _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Leaf>(_self->v())) {
            _result = true;
          } else {
            const auto &[l, _, _] = std::get<Node>(_self->v());
            auto go = [&](const List<std::string> &m, bool) -> bool {
              const List<std::string> *cur_m = &m;
              while (const auto *c =
                         std::get_if<List<std::string>::Cons>(&cur_m->v())) {
                const auto &[_, rest] = *c;
                bool _tmp1 = l->g2();
                cur_m = rest.get();
              }
              return true;
            };
            _stack.emplace_back(_after_g2{l});
            _stack.emplace_back(_call{l.get()});
          }
        } else {
          auto [l] = std::move(std::get<_after_g2>(_popped));
          _stack.pop_back();
          auto go = [&](const List<std::string> &m, bool) -> bool {
            const List<std::string> *cur_m = &m;
            while (const auto *c =
                       std::get_if<List<std::string>::Cons>(&cur_m->v())) {
              const auto &[_, rest] = *c;
              bool _tmp1 = l->g2();
              cur_m = rest.get();
            }
            return true;
          };
          _result =
              go(List<std::string>::cons(
                  "a", List<std::string>::cons("b", List<std::string>::nil())),
                 _result);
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
        std::shared_ptr<tree> l;
        uint64_t x;
        const tree *r;
      };

      struct _after_second_tree_rect {
        std::shared_ptr<tree> l;
        uint64_t x;
        const tree *r;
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
            const auto &[l, x, r] = std::get<Node>(_self->v());
            _stack.emplace_back(_after_first_tree_rect{l, x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [l, x, r_ptr] =
              std::move(std::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(
              _after_second_tree_rect{std::move(l), x, &r, std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          const tree &r = *std::get<_after_second_tree_rect>(_popped).r;
          auto [l, x, _, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          _result =
              node(*l, std::move(tree_rect_result), x, r, std::move(_result));
        }
      }
      return _result;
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

    template <typename T1, typename F> T1 ptree_rec(T1 pLeaf, F &&pNode) const {
      return this->template ptree_rect<T1>(std::move(pLeaf), pNode);
    }

    template <typename T1, typename F>
    T1 ptree_rect(T1 pLeaf, F &&pNode) const {
      const ptree<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A a;
        const ptree<A> *p1;
      };

      struct _after_second_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A a;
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
          if (std::holds_alternative<PLeaf>(_self->v())) {
            _result = pLeaf;
          } else {
            const auto &[p0, a, p1] = std::get<PNode>(_self->v());
            _stack.emplace_back(_after_first_ptree_rect{p0, a, p1.get()});
            _stack.emplace_back(_call{p0.get()});
          }
        } else if (std::holds_alternative<_after_first_ptree_rect>(_popped)) {
          auto [p0, a, p1_ptr] =
              std::move(std::get<_after_first_ptree_rect>(_popped));
          _stack.pop_back();
          const ptree<A> &p1 = *p1_ptr;
          _stack.emplace_back(_after_second_ptree_rect{
              std::move(p0), std::move(a), &p1, std::move(_result)});
          _stack.emplace_back(_call{p1_ptr});
        } else {
          const ptree<A> &p1 = *std::get<_after_second_ptree_rect>(_popped).p1;
          auto [p0, a, _, ptree_rect_result] =
              std::move(std::get<_after_second_ptree_rect>(_popped));
          _stack.pop_back();
          _result = pNode(*p0, std::move(ptree_rect_result), a, p1,
                          std::move(_result));
        }
      }
      return _result;
    }
  };

  static inline const bool result =
      tree::node(tree::node(tree::leaf(), 1, tree::leaf()), 2,
                 tree::leaf())
          .g2();
};
