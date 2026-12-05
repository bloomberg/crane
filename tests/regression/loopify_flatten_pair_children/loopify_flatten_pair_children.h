#pragma once
/// @file
/// Loopify decline, found extracting qedb with `Set Crane Loopify`: its B+tree
/// `flatten` (`Storage/BTree/Node.v`) recursed through a lambda mapped over a
/// node's list of (child, separator) pairs, and Loopify gave up
/// (`a self-call survived the transform`), an error under
/// `Set Crane Loopify Strict`. `map pflatten` over plain children was reported
/// loopified while its machine resumed with `cs->map(pflatten)`, one C++ stack
/// level per tree level: the survivor check did not count the function named as
/// a value.
///
/// Fixed in three parts. `Core_passes.Specialize.continuations` now specializes
/// a call of a recursive function to a closure calling the loopified group -- a
/// closed lambda, or a member named as a value, eta-expanded -- that it passes
/// unchanged to itself: `map (fun cp => flatten (fst cp)) cs` becomes a local
/// fixpoint calling `flatten` directly. The recursion plan adopts that fixpoint
/// although it yields `list (list nat)`, not `list nat`
/// (`Core_plan.Recursion.adopted`), and the frame machine keeps one result slot
/// per type its entries return (`_result`, `_result_map`): a return assigns its
/// entry's slot, a resume reads the slot of the entry it called
/// (`Control_to_cpp.Frame`). `flatten` and the traversal are one machine, with
/// no C++ recursion; the test runs both shapes on trees 100000 deep. Each shape
/// is in a module of its own, where its function is not generated as a method:
/// a method's machine adopts nothing, and its receiver, a pointer, could not
/// point into a pair a frame holds. And the survivor check counts a function of
/// the group named as a value (`Control_to_cpp.Analysis.names_as_value`).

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

  template <typename T1> List<T1> concat() const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_concat {
      List<T1> x;
    };

    using _frame = std::variant<_call, _after_concat>;
    List<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<typename List<List<T1>>::Nil>(_self->v())) {
          _result = List<T1>::nil();
        } else {
          const auto &[x, l0] =
              std::get<typename List<List<T1>>::Cons>(_self->v());
          _stack.emplace_back(_after_concat{x});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_concat>(_popped));
        _stack.pop_back();
        _result = x.app(std::move(_result));
      }
    }
    return _result;
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }

  /// Concatenation of two lists.
  List<A> app(List<A> m0) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m0);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct LoopifyFlattenPairChildren {
  struct Pairs {
    struct tree {
      // TYPES
      struct Leaf {
        List<uint64_t> a0;
      };

      struct Node {
        std::shared_ptr<List<std::pair<tree, uint64_t>>> a0;
        std::shared_ptr<tree> a1;
      };

      using variant_t = std::variant<Leaf, Node>;

    private:
      // DATA
      variant_t v_;

    public:
      // CREATORS
      tree() {}

      explicit tree(Leaf _v) : v_(std::move(_v)) {}

      explicit tree(Node _v) : v_(std::move(_v)) {}

      static tree leaf(List<uint64_t> a0) { return tree(Leaf{std::move(a0)}); }

      static tree node(List<std::pair<tree, uint64_t>> a0,
                       crane::shared_child_slot<tree> a1) {
        return tree(Node{
            std::make_shared<List<std::pair<tree, uint64_t>>>(std::move(a0)),
            a1.take()});
      }

      // MANIPULATORS
      ~tree() {
        // Release the children this node alone owns in a loop, not recursively,
        // so a deep value cannot overflow the stack.
        if (std::holds_alternative<Leaf>(v_mut())) {
          return;
        }
        crane::small_vector<std::shared_ptr<tree>> _stack = {};
        auto _drain = [&](variant_t &_v) {
          if (auto *_alt = std::get_if<Node>(&_v)) {
            if (_alt->a0 && _alt->a0.use_count() == 1) {
              std::atomic_thread_fence(std::memory_order_acquire);
              crane::small_vector<
                  std::shared_ptr<List<std::pair<tree, uint64_t>>>> _hw1;
              if (auto *_ha5 =
                      std::get_if<List<std::pair<tree, uint64_t>>::Cons>(
                          &_alt->a0->v_mut())) {
                _stack.push_back(
                    std::make_shared<tree>(std::move(_ha5->a.first)));
                _hw1.push_back(std::move(_ha5->l));
              }
              while (!_hw1.empty()) {
                auto _hw1p = std::move(_hw1.back());
                _hw1.pop_back();
                if (!_hw1p || _hw1p.use_count() != 1) {
                  continue;
                }
                std::atomic_thread_fence(std::memory_order_acquire);
                auto &_hw1e = *_hw1p;
                if (auto *_ha3 =
                        std::get_if<List<std::pair<tree, uint64_t>>::Cons>(
                            &_hw1e.v_mut())) {
                  _stack.push_back(
                      std::make_shared<tree>(std::move(_ha3->a.first)));
                  _hw1.push_back(std::move(_ha3->l));
                }
              }
              _alt->a0.reset();
            }
            if (_alt->a1 && _alt->a1.use_count() == 1) {
              _stack.push_back(std::move(_alt->a1));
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
    };

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const List<uint64_t> &>
    static P tree_rect(F &&leaf, G &&node, const tree &t) {
      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *t;
      };

      struct _after_tree_rect {
        std::shared_ptr<List<std::pair<tree, uint64_t>>> l;
        std::shared_ptr<tree> t0;
      };

      using _frame = std::variant<_call, _after_tree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{&t});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          const tree &t = *std::get<_call>(_popped).t;
          _stack.pop_back();
          if (std::holds_alternative<tree::Leaf>(t.v())) {
            const auto &[l] = std::get<tree::Leaf>(t.v());
            _result = leaf(l);
          } else {
            const auto &[l, t0] = std::get<tree::Node>(t.v());
            _stack.emplace_back(_after_tree_rect{l, t0});
            _stack.emplace_back(_call{t0.get()});
          }
        } else {
          auto [l, t0] = std::move(std::get<_after_tree_rect>(_popped));
          _stack.pop_back();
          _result = node(*l, *t0, std::move(_result));
        }
      }
      return _result;
    }

    template <typename P, typename F, typename G>
    static P tree_rec(F &&leaf, G &&node, const tree &t) {
      return tree_rect<P>(leaf, node, t);
    }

    static List<uint64_t> flatten(const tree &t);
    static inline const uint64_t m =
        flatten(tree::node(
            List<std::pair<tree, uint64_t>>::cons(
                std::make_pair(
                    tree::leaf(List<uint64_t>::cons(
                        1, List<uint64_t>::cons(2, List<uint64_t>::nil()))),
                    UINT64_C(3)),
                List<std::pair<tree, uint64_t>>::cons(
                    std::make_pair(
                        tree::leaf(
                            List<uint64_t>::cons(3, List<uint64_t>::nil())),
                        UINT64_C(4)),
                    List<std::pair<tree, uint64_t>>::nil())),
            tree::leaf(List<uint64_t>::cons(4,
                                            List<uint64_t>::nil()))))
            .length();
  };

  /// The same traversal with the function itself mapped over plain children.
  struct Plain {
    struct ptree {
      // TYPES
      struct PLeaf {
        List<uint64_t> a0;
      };

      struct PNode {
        std::shared_ptr<List<ptree>> a0;
        std::shared_ptr<ptree> a1;
      };

      using variant_t = std::variant<PLeaf, PNode>;

    private:
      // DATA
      variant_t v_;

    public:
      // CREATORS
      ptree() {}

      explicit ptree(PLeaf _v) : v_(std::move(_v)) {}

      explicit ptree(PNode _v) : v_(std::move(_v)) {}

      static ptree pleaf(List<uint64_t> a0) {
        return ptree(PLeaf{std::move(a0)});
      }

      static ptree pnode(List<ptree> a0, crane::shared_child_slot<ptree> a1) {
        return ptree(
            PNode{std::make_shared<List<ptree>>(std::move(a0)), a1.take()});
      }

      // MANIPULATORS
      ~ptree() {
        // Release the children this node alone owns in a loop, not recursively,
        // so a deep value cannot overflow the stack.
        if (std::holds_alternative<PLeaf>(v_mut())) {
          return;
        }
        crane::small_vector<std::shared_ptr<ptree>> _stack = {};
        auto _drain = [&](variant_t &_v) {
          if (auto *_alt = std::get_if<PNode>(&_v)) {
            if (_alt->a0 && _alt->a0.use_count() == 1) {
              std::atomic_thread_fence(std::memory_order_acquire);
              auto _lp = _alt->a0.get();
              while (std::holds_alternative<List<ptree>::Cons>(_lp->v())) {
                auto &_lc = std::get<List<ptree>::Cons>(_lp->v_mut());
                _stack.push_back(std::make_shared<ptree>(std::move(_lc.a)));
                if (_lc.l && _lc.l.use_count() == 1) {
                  std::atomic_thread_fence(std::memory_order_acquire);
                  _lp = _lc.l.get();
                } else {
                  break;
                }
              }
              _alt->a0.reset();
            }
            if (_alt->a1 && _alt->a1.use_count() == 1) {
              _stack.push_back(std::move(_alt->a1));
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
    };

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const List<uint64_t> &>
    static P ptree_rect(F &&pLeaf, G &&pNode, const ptree &p) {
      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ptree *p;
      };

      struct _after_ptree_rect {
        std::shared_ptr<List<ptree>> l;
        std::shared_ptr<ptree> p0;
      };

      using _frame = std::variant<_call, _after_ptree_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{&p});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          const ptree &p = *std::get<_call>(_popped).p;
          _stack.pop_back();
          if (std::holds_alternative<ptree::PLeaf>(p.v())) {
            const auto &[l] = std::get<ptree::PLeaf>(p.v());
            _result = pLeaf(l);
          } else {
            const auto &[l, p0] = std::get<ptree::PNode>(p.v());
            _stack.emplace_back(_after_ptree_rect{l, p0});
            _stack.emplace_back(_call{p0.get()});
          }
        } else {
          auto [l, p0] = std::move(std::get<_after_ptree_rect>(_popped));
          _stack.pop_back();
          _result = pNode(*l, *p0, std::move(_result));
        }
      }
      return _result;
    }

    template <typename P, typename F, typename G>
    static P ptree_rec(F &&pLeaf, G &&pNode, const ptree &p) {
      return ptree_rect<P>(pLeaf, pNode, p);
    }

    static List<uint64_t> pflatten(const ptree &t);
    static constexpr uint64_t pm = 4;
  };
};
