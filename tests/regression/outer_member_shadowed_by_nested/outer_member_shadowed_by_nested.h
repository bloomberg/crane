#pragma once
/// @file
/// Crane bug: a reference from a nested module to an outer definition is
/// printed with the shortest path that names it from the outer scope, without
/// checking what that path names where it is printed.
/// - `Sub.f n := 2 * OuterMemberShadowedByNested.f n` is emitted inside `Sub`
/// as `2 * f(n)`: `Sub::f` calling itself. Clang notices only because of
/// `-Winfinite-recursion` under `-Werror`.
/// - `Sub.k := OuterMemberShadowedByNested.k + 1` is emitted as
/// `static inline const uint64_t k = (k + 1);`, which initialises `k` from
/// itself, silently.
/// - A module `Node` next to a constructor `Node`: inside the methodified
/// `sum`, `Node.bonus` is printed as `Node::bonus`, which names the
/// constructor's struct `tree::Node`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct OuterMemberShadowedByNested {
  static uint64_t f(uint64_t n);
  static constexpr uint64_t k = 10;

  struct Sub {
    static uint64_t f(uint64_t n);
    static inline const uint64_t k =
        OuterMemberShadowedByNested::k + UINT64_C(1);
  };

  static inline const uint64_t shadowed = Sub::f(3) + Sub::k;

  struct Node {
    static constexpr uint64_t bonus = 7;
  };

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

    uint64_t sum() const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_sum {
        uint64_t x;
        const tree *r;
      };

      struct _after_second_sum {
        uint64_t x;
        uint64_t sum_result;
      };

      using _frame = std::variant<_call, _after_first_sum, _after_second_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Leaf>(_self->v())) {
            _result = OuterMemberShadowedByNested::Node::bonus;
          } else {
            const auto &[l, x, r] = std::get<Node>(_self->v());
            _stack.emplace_back(_after_first_sum{x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_sum>(_popped)) {
          auto [x, r_ptr] = std::move(std::get<_after_first_sum>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_sum{x, _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, sum_result] =
              std::move(std::get<_after_second_sum>(_popped));
          _stack.pop_back();
          _result = sum_result + x + _result;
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

  struct reader {
    // DATA
    crane::fn<uint64_t(uint64_t)> a0;

    // ACCESSORS
    reader clone() const { return {a0}; }

    // CREATORS
    static reader reader0(crane::fn<uint64_t(uint64_t)> a0) {
      return {std::move(a0)};
    }

    template <typename P, typename F> P reader_rec(F &&reader0) const {
      return this->template reader_rect<P>(reader0);
    }

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &,
                                     const crane::fn<uint64_t(uint64_t)> &>
    P reader_rect(F &&reader0) const {
      const auto &[n] = *this;
      return reader0(n);
    }
  };

  static reader read_with(tree t);
  static inline const uint64_t with_bonus =
      tree::node(tree::leaf(), 1, tree::leaf()).sum() + []() {
        const auto &_sv = read_with(tree::leaf());
        const auto &[g] = _sv;
        return g(UINT64_C(0));
      }();
};
