#pragma once
/// @file
/// A definition whose result is a function of `tree` becomes a method of
/// `tree`, the eta-expanded argument being `*this`. Its body turns a local fix
/// into a loop, called once and opened in place, its parameters bound to the
/// call's arguments. The fix's unused accumulator (an anonymous binder, `_x`)
/// and its eta-expanded parameter (`x`) were renamed apart as `_lc1` before
/// each, which spells both `_lc1_x`, so they came back under one name: const
/// crane::fn\<std::optional\<uint64_t\>(tree)\> \&_x0 = [](...) {...}; const
/// tree \&_x0 = *this; Opening a lambda now mints one distinct name per binder
/// name; the receiver is `x0`. Needs a second (nested) inductive `rose` in the
/// module, without which `g` is not a method of `tree` and its argument is no
/// `*this` needing a binding. Found by cranefuzz (round 46, FZ_SEP mode, seed
/// 46007; not specific to separate extraction). Expected: compiles; `t = 1`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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

struct MethodLoopUnusedParamNameClash {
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

    std::optional<uint64_t> g(const List<uint64_t> &l0) const {
      if (std::holds_alternative<List<uint64_t>::Nil>(l0.v())) {
        return std::optional<uint64_t>();
      }
      const auto &[_, r] = std::get<List<uint64_t>::Cons>(l0.v());
      const List<uint64_t> &l = *r;
      const crane::fn<std::optional<uint64_t>(tree)> &_x0 =
          [](const tree &) { return std::optional<uint64_t>(); };
      const tree &x0 = *this;
      const List<uint64_t> *cur_l = &l;
      while (const auto *c = std::get_if<List<uint64_t>::Cons>(&cur_l->v())) {
        const auto &[_, rest] = *c;
        cur_l = rest.get();
      }
      return std::optional<uint64_t>();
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
        std::shared_ptr<tree> t1;
        uint64_t n;
        const tree *t2;
      };

      struct _after_second_tree_rect {
        std::shared_ptr<tree> t1;
        uint64_t n;
        const tree *t2;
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
            const auto &[t1, n, t2] = std::get<Node>(_self->v());
            _stack.emplace_back(_after_first_tree_rect{t1, n, t2.get()});
            _stack.emplace_back(_call{t1.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [t1, n, t2_ptr] =
              std::move(std::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t2 = *t2_ptr;
          _stack.emplace_back(_after_second_tree_rect{std::move(t1), n, &t2,
                                                      std::move(_result)});
          _stack.emplace_back(_call{t2_ptr});
        } else {
          const tree &t2 = *std::get<_after_second_tree_rect>(_popped).t2;
          auto [t1, n, _, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          _result =
              node(*t1, std::move(tree_rect_result), n, t2, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct rose {
    // TYPES
    struct RNode {
      uint64_t a0;
      std::shared_ptr<List<rose>> a1;
    };

    using variant_t = std::variant<RNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rose() {}

    explicit rose(RNode _v) : v_(std::move(_v)) {}

    static rose rnode(uint64_t a0, List<rose> a1) {
      return rose(RNode{a0, std::make_shared<List<rose>>(std::move(a1))});
    }

    // MANIPULATORS
    ~rose() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<std::shared_ptr<rose>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<RNode>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (std::holds_alternative<List<rose>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<rose>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<rose>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->a1.reset();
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

    rose(const rose &) = default;
    rose &operator=(const rose &) = default;
    rose(rose &&) = default;
    rose &operator=(rose &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename P, typename F> P rose_rec(F &&rNode) const {
      return this->template rose_rect<P>(rNode);
    }

    template <typename P, typename F> P rose_rect(F &&rNode) const {
      const auto &[n, l] = std::get<RNode>(this->v());
      return rNode(n, *l);
    }
  };

  static inline const uint64_t t = []() -> uint64_t {
    auto _cs =
        tree::leaf().g(List<uint64_t>::cons(
            1, List<uint64_t>::cons(2, List<uint64_t>::nil())));
    if (_cs.has_value()) {
      return 2;
    } else {
      return 1;
    }
  }();
};
