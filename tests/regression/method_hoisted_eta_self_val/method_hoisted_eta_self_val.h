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

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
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

      template <typename P, typename F1> P tree_rect(P f, F1 &&f0) const {
        const tree *_self = this;

        // Explicit stack for the non-tail recursion of tree_rect.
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
            auto &&_sv = *_self;
            if (std::holds_alternative<tree::Leaf>(_sv.v())) {
              _result = f;
            } else {
              const auto &[l, x, r] = std::get<tree::Node>(_sv.v());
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
            auto [l, x, r_ptr, tree_rect_result] =
                std::move(std::get<_after_second_tree_rect>(_popped));
            _stack.pop_back();
            const tree &r = *r_ptr;
            _result =
                f0(*l, std::move(tree_rect_result), x, r, std::move(_result));
          }
        }
        return _result;
      }

      template <typename P, typename F1> P tree_rec(P f, F1 &&f0) const {
        return this->template tree_rect<P>(std::move(f), f0);
      }

      uint64_t sf4(bool, uint64_t a0) const {
        // Built on the first call and immortal: every thread reads it without
        // touching its counts.
        static const auto fold_left_1 = crane::immortal(List<bool>::cons(
            true, List<bool>::nil())
                                                            .template fold_left<
            crane::fn<uint64_t(uint64_t)>>(
            [](crane::fn<uint64_t(uint64_t)>, bool) {
              auto _pa0 =
                  List<uint64_t>::cons(UINT64_C(7), List<uint64_t>::nil());
              return [=](uint64_t _x0) -> uint64_t { return f2(_pa0, _x0); };
            },
            [](uint64_t) { return UINT64_C(0); }));
        return fold_left_1(a0);
      }
    };

    static uint64_t f2(const List<uint64_t> &a, uint64_t b);
  };

  static inline const uint64_t t_1 = Tree::tree::leaf().sf4(true, UINT64_C(3));
};
