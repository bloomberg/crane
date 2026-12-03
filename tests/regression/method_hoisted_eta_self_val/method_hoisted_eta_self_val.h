#pragma once
/// @file
/// Found by Ephyra (round 19). A method whose receiver is not its first
/// argument (`sf4 (c : bool) (t : tree)` in the eponymous module `Tree`),
/// returning a closed `fold_left` whose step returns the partial application
/// `f2 [7]`.
///
/// Fixed: neither `c` nor `t` is read, so both binders are named apart as `_x`
/// and `_x0`, and the eta-expansion of `f2 [7]` names its own parameter `_x0`
/// as well. Substituting the receiver by `*this` was not capture-avoiding: it
/// rewrote the lambda's read of its parameter, which then printed unnamed, and
/// the closure's `*this` became the receiver's copy `_self_val` ("use of
/// undeclared identifier '_self_val'"), declared after the hoisted static that
/// read it. The substitution now stops at a lambda binding the same name.
/// Expected `t_1 = 4`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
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
};

struct MethodHoistedEtaSelfVal {
  struct Tree {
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

        using _frame = std::variant<_call, _after_first_tree_rect,
                                    _after_second_tree_rect>;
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
            _stack.emplace_back(_after_second_tree_rect{std::move(l), x, &r,
                                                        std::move(_result)});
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

      template <typename P, typename F> P tree_rec(P leaf, F &&node) const {
        return this->template tree_rect<P>(std::move(leaf), node);
      }

      uint64_t sf4(bool, uint64_t b) const {
        return f2(List<uint64_t>::cons(7, List<uint64_t>::nil()), b);
      }
    };

    static uint64_t f2(const List<uint64_t> &a, uint64_t b);
  };

  static inline const uint64_t t_1 = Tree::tree::leaf().sf4(true, 3);
};
