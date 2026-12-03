#pragma once
/// @file
/// `Set Crane Reuse` over `Set Crane SharedVariant`: a match on a value no one
/// else holds rebuilds its constructor in the matched block. A search tree
/// updated along a path, and a list mapped, keep their blocks when unique; a
/// tree still held elsewhere is copied, and the other holder sees it unchanged.

#include "crane_variant.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstdint>
#include <memory>
#include <optional>
#include <utility>

struct SharedVariantReuse {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      crane::shared_box<tree> a0;
      uint64_t a1;
      uint64_t a2;
      crane::shared_box<tree> a3;
    };

    using variant_t = crane::shared_variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(_v) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf() { return tree(Leaf{}); }

    static tree node(tree a0, uint64_t a1, uint64_t a2, tree a3) {
      return tree(Node{crane::shared_box<tree>::make(std::move(a0)), a1, a2,
                       crane::shared_box<tree>::make(std::move(a3))});
    }

    static tree node_crane_reuse(tree _tok, tree a0, uint64_t a1, uint64_t a2,
                                 tree a3) {
      auto _alt = Node{crane::shared_box<tree>::make(std::move(a0)), a1, a2,
                       crane::shared_box<tree>::make(std::move(a3))};
      if (_tok.v_.try_reuse(std::move(_alt))) {
        return _tok;
      }
      return tree(Node{std::move(_alt)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    std::optional<uint64_t> find(uint64_t k) const {
      const tree *cur = this;
      while (const auto *n = crane::get_if<Node>(&cur->v())) {
        const auto &[l, k_, v, r] = *n;
        if (k < k_) {
          cur = l.get();
        } else if (k_ < k) {
          cur = r.get();
        } else {
          return std::make_optional<uint64_t>(v);
        }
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
        crane::shared_box<tree> t0;
        uint64_t n;
        uint64_t n0;
        const tree *t1;
      };

      struct _after_second_tree_rect {
        crane::shared_box<tree> t0;
        uint64_t n;
        uint64_t n0;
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
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          if (crane::holds_alternative<Leaf>(_self->v())) {
            _result = leaf;
          } else {
            const auto &[t0, n, n0, t1] = crane::get<Node>(_self->v());
            _stack.emplace_back(_after_first_tree_rect{t0, n, n0, t1.get()});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (crane::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [t0, n, n0, t1_ptr] =
              std::move(crane::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _stack.emplace_back(_after_second_tree_rect{std::move(t0), n, n0, &t1,
                                                      std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else {
          const tree &t1 = *crane::get<_after_second_tree_rect>(_popped).t1;
          auto [t0, n, n0, _, tree_rect_result] =
              std::move(crane::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          _result = node(*t0, std::move(tree_rect_result), n, n0, t1,
                         std::move(_result));
        }
      }
      return _result;
    }
  };

  static tree insert(uint64_t k, uint64_t v, tree t);

  struct lst {
    // TYPES
    struct Nil {};

    struct Cons {
      uint64_t a0;
      crane::shared_box<lst> a1;
    };

    using variant_t = crane::shared_variant<Nil, Cons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    lst() {}

    explicit lst(Nil _v) : v_(_v) {}

    explicit lst(Cons _v) : v_(std::move(_v)) {}

    static lst nil() { return lst(Nil{}); }

    static lst cons(uint64_t a0, lst a1) {
      return lst(Cons{a0, crane::shared_box<lst>::make(std::move(a1))});
    }

    static lst cons_crane_reuse(lst _tok, uint64_t a0, lst a1) {
      auto _alt = Cons{a0, crane::shared_box<lst>::make(std::move(a1))};
      if (_tok.v_.try_reuse(std::move(_alt))) {
        return _tok;
      }
      return lst(Cons{std::move(_alt)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t total() const {
      const lst *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const lst *_self;
      };

      struct _after_total {
        uint64_t x;
      };

      using _frame = std::variant<_call, _after_total>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          if (crane::holds_alternative<Nil>(_self->v())) {
            _result = 0;
          } else {
            const auto &[x, xs] = crane::get<Cons>(_self->v());
            _stack.emplace_back(_after_total{x});
            _stack.emplace_back(_call{xs.get()});
          }
        } else {
          auto [x] = std::move(crane::get<_after_total>(_popped));
          _stack.pop_back();
          _result = x + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F> P lst_rec(P nil, F &&cons) const {
      return this->template lst_rect<P>(std::move(nil), cons);
    }

    template <typename P, typename F> P lst_rect(P nil, F &&cons) const {
      const lst *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const lst *_self;
      };

      struct _after_lst_rect {
        uint64_t n;
        crane::shared_box<lst> l0;
      };

      using _frame = std::variant<_call, _after_lst_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (crane::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(crane::get<_call>(_popped));
          _stack.pop_back();
          if (crane::holds_alternative<Nil>(_self->v())) {
            _result = nil;
          } else {
            const auto &[n, l0] = crane::get<Cons>(_self->v());
            _stack.emplace_back(_after_lst_rect{n, l0});
            _stack.emplace_back(_call{l0.get()});
          }
        } else {
          auto [n, l0] = std::move(crane::get<_after_lst_rect>(_popped));
          _stack.pop_back();
          _result = cons(n, *l0, std::move(_result));
        }
      }
      return _result;
    }
  };

  static lst bump(lst l);
};
