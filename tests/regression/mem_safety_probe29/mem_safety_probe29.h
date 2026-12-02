#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct MemSafetyProbe29 {
  /// An inner tree type — value type with recursive children.
  struct inner {
    // TYPES
    struct ILeaf {};

    struct INode {
      std::shared_ptr<inner> a0;
      uint64_t a1;
      std::shared_ptr<inner> a2;
    };

    using variant_t = std::variant<ILeaf, INode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    inner() {}

    explicit inner(ILeaf _v) : v_(_v) {}

    explicit inner(INode _v) : v_(std::move(_v)) {}

    static inner ileaf() { return inner(ILeaf{}); }

    static inner inode(crane::shared_child_slot<inner> a0, uint64_t a1,
                       crane::shared_child_slot<inner> a2) {
      return inner(INode{a0.take(), a1, a2.take()});
    }

    // MANIPULATORS
    ~inner() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<ILeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<INode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<inner>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<INode>(&_v)) {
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

    inner(const inner &) = default;
    inner &operator=(const inner &) = default;
    inner(inner &&) = default;
    inner &operator=(inner &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// TEST 3: Transform outer tree — rebuild with modified inner values.
    inner double_inner() const {
      const inner *_self = this;

      // Explicit stack for the non-tail recursion of double_inner.
      struct _call {
        const inner *_self;
      };

      struct _after_first_double_inner {
        uint64_t v;
        const inner *r;
      };

      struct _after_second_double_inner {
        uint64_t v;
        inner double_inner_result;
      };

      using _frame = std::variant<_call, _after_first_double_inner,
                                  _after_second_double_inner>;
      inner _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<inner::ILeaf>(_sv.v())) {
            _result = inner::ileaf();
          } else {
            const auto &[l, v, r] = std::get<inner::INode>(_sv.v());
            _stack.emplace_back(_after_first_double_inner{v, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_double_inner>(_popped)) {
          auto [v, r_ptr] =
              std::move(std::get<_after_first_double_inner>(_popped));
          _stack.pop_back();
          const inner &r = *r_ptr;
          _stack.emplace_back(_after_second_double_inner{v,
                                                         std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [v, double_inner_result] =
              std::move(std::get<_after_second_double_inner>(_popped));
          _stack.pop_back();
          _result = inner::inode(std::move(double_inner_result),
                                 v * UINT64_C(2), std::move(_result));
        }
      }
      return _result;
    }

    uint64_t inner_sum() const {
      const inner *_self = this;

      // Explicit stack for the non-tail recursion of inner_sum.
      struct _call {
        const inner *_self;
      };

      struct _after_first_inner_sum {
        uint64_t v;
        const inner *r;
      };

      struct _after_second_inner_sum {
        uint64_t v;
        uint64_t inner_sum_result;
      };

      using _frame =
          std::variant<_call, _after_first_inner_sum, _after_second_inner_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<inner::ILeaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[l, v, r] = std::get<inner::INode>(_sv.v());
            _stack.emplace_back(_after_first_inner_sum{v, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_inner_sum>(_popped)) {
          auto [v, r_ptr] =
              std::move(std::get<_after_first_inner_sum>(_popped));
          _stack.pop_back();
          const inner &r = *r_ptr;
          _stack.emplace_back(_after_second_inner_sum{v, _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [v, inner_sum_result] =
              std::move(std::get<_after_second_inner_sum>(_popped));
          _stack.pop_back();
          _result = inner_sum_result + v + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F1> P inner_rec(P f, F1 &&f0) const {
      return this->template inner_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P inner_rect(P f, F1 &&f0) const {
      const inner *_self = this;

      // Explicit stack for the non-tail recursion of inner_rect.
      struct _call {
        const inner *_self;
      };

      struct _after_first_inner_rect {
        std::shared_ptr<inner> i0;
        uint64_t n;
        const inner *i1;
      };

      struct _after_second_inner_rect {
        std::shared_ptr<inner> i0;
        uint64_t n;
        const inner *i1;
        P inner_rect_result;
      };

      using _frame = std::variant<_call, _after_first_inner_rect,
                                  _after_second_inner_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<inner::ILeaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[i0, n, i1] = std::get<inner::INode>(_sv.v());
            _stack.emplace_back(_after_first_inner_rect{i0, n, i1.get()});
            _stack.emplace_back(_call{i0.get()});
          }
        } else if (std::holds_alternative<_after_first_inner_rect>(_popped)) {
          auto [i0, n, i1_ptr] =
              std::move(std::get<_after_first_inner_rect>(_popped));
          _stack.pop_back();
          const inner &i1 = *i1_ptr;
          _stack.emplace_back(_after_second_inner_rect{std::move(i0), n, &i1,
                                                       std::move(_result)});
          _stack.emplace_back(_call{i1_ptr});
        } else {
          auto [i0, n, i1_ptr, inner_rect_result] =
              std::move(std::get<_after_second_inner_rect>(_popped));
          _stack.pop_back();
          const inner &i1 = *i1_ptr;
          _result =
              f0(*i0, std::move(inner_rect_result), n, i1, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// An outer tree type with an inner tree as a non-recursive field.
  struct outer {
    // TYPES
    struct OLeaf {};

    struct ONode {
      std::shared_ptr<outer> a0;
      inner a1;
      std::shared_ptr<outer> a2;
    };

    using variant_t = std::variant<OLeaf, ONode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    outer() {}

    explicit outer(OLeaf _v) : v_(_v) {}

    explicit outer(ONode _v) : v_(std::move(_v)) {}

    static outer oleaf() { return outer(OLeaf{}); }

    static outer onode(crane::shared_child_slot<outer> a0, inner a1,
                       crane::shared_child_slot<outer> a2) {
      return outer(ONode{a0.take(), std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~outer() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<OLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<ONode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<outer>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<ONode>(&_v)) {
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

    outer(const outer &) = default;
    outer &operator=(const outer &) = default;
    outer(outer &&) = default;
    outer &operator=(outer &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// TEST 6: Dup outer tree — use outer value twice.
    std::pair<outer, outer> dup_outer() const {
      return std::make_pair(*this, *this);
    }

    outer transform_outer() const {
      const outer *_self = this;

      // Explicit stack for the non-tail recursion of transform_outer.
      struct _call {
        const outer *_self;
      };

      struct _after_first_transform_outer {
        inner i;
        const outer *r;
      };

      struct _after_second_transform_outer {
        inner i;
        outer transform_outer_result;
      };

      using _frame = std::variant<_call, _after_first_transform_outer,
                                  _after_second_transform_outer>;
      outer _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<outer::OLeaf>(_sv.v())) {
            _result = outer::oleaf();
          } else {
            const auto &[l, i, r] = std::get<outer::ONode>(_sv.v());
            _stack.emplace_back(_after_first_transform_outer{i, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (
                std::holds_alternative<_after_first_transform_outer>(_popped)) {
          auto [i, r_ptr] =
              std::move(std::get<_after_first_transform_outer>(_popped));
          _stack.pop_back();
          const outer &r = *r_ptr;
          _stack.emplace_back(
              _after_second_transform_outer{std::move(i), std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [i, transform_outer_result] =
              std::move(std::get<_after_second_transform_outer>(_popped));
          _stack.pop_back();
          _result = outer::onode(std::move(transform_outer_result),
                                 i.double_inner(), std::move(_result));
        }
      }
      return _result;
    }

    uint64_t outer_sum() const {
      const outer *_self = this;

      // Explicit stack for the non-tail recursion of outer_sum.
      struct _call {
        const outer *_self;
      };

      struct _after_first_outer_sum {
        inner i;
        const outer *r;
      };

      struct _after_second_outer_sum {
        inner i;
        uint64_t outer_sum_result;
      };

      using _frame =
          std::variant<_call, _after_first_outer_sum, _after_second_outer_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<outer::OLeaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[l, i, r] = std::get<outer::ONode>(_sv.v());
            _stack.emplace_back(_after_first_outer_sum{i, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_outer_sum>(_popped)) {
          auto [i, r_ptr] =
              std::move(std::get<_after_first_outer_sum>(_popped));
          _stack.pop_back();
          const outer &r = *r_ptr;
          _stack.emplace_back(_after_second_outer_sum{std::move(i), _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [i, outer_sum_result] =
              std::move(std::get<_after_second_outer_sum>(_popped));
          _stack.pop_back();
          _result = outer_sum_result + i.inner_sum() + _result;
        }
      }
      return _result;
    }

    template <typename P, typename F1> P outer_rec(P f, F1 &&f0) const {
      return this->template outer_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P outer_rect(P f, F1 &&f0) const {
      const outer *_self = this;

      // Explicit stack for the non-tail recursion of outer_rect.
      struct _call {
        const outer *_self;
      };

      struct _after_first_outer_rect {
        std::shared_ptr<outer> o0;
        inner i;
        const outer *o1;
      };

      struct _after_second_outer_rect {
        std::shared_ptr<outer> o0;
        inner i;
        const outer *o1;
        P outer_rect_result;
      };

      using _frame = std::variant<_call, _after_first_outer_rect,
                                  _after_second_outer_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<outer::OLeaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[o0, i, o1] = std::get<outer::ONode>(_sv.v());
            _stack.emplace_back(_after_first_outer_rect{o0, i, o1.get()});
            _stack.emplace_back(_call{o0.get()});
          }
        } else if (std::holds_alternative<_after_first_outer_rect>(_popped)) {
          auto [o0, i, o1_ptr] =
              std::move(std::get<_after_first_outer_rect>(_popped));
          _stack.pop_back();
          const outer &o1 = *o1_ptr;
          _stack.emplace_back(_after_second_outer_rect{
              std::move(o0), std::move(i), &o1, std::move(_result)});
          _stack.emplace_back(_call{o1_ptr});
        } else {
          auto [o0, i, o1_ptr, outer_rect_result] =
              std::move(std::get<_after_second_outer_rect>(_popped));
          _stack.pop_back();
          const outer &o1 = *o1_ptr;
          _result =
              f0(*o0, std::move(outer_rect_result), i, o1, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// An expression type with varying constructor arities.
  struct expr {
    // TYPES
    struct Lit {
      uint64_t a0;
    };

    struct Neg {
      std::shared_ptr<expr> a0;
    };

    struct Add {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    struct Mul {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    using variant_t = std::variant<Lit, Neg, Add, Mul>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Lit _v) : v_(std::move(_v)) {}

    explicit expr(Neg _v) : v_(std::move(_v)) {}

    explicit expr(Add _v) : v_(std::move(_v)) {}

    explicit expr(Mul _v) : v_(std::move(_v)) {}

    static expr lit(uint64_t a0) { return expr(Lit{a0}); }

    static expr neg(crane::shared_child_slot<expr> a0) {
      return expr(Neg{a0.take()});
    }

    static expr add(crane::shared_child_slot<expr> a0,
                    crane::shared_child_slot<expr> a1) {
      return expr(Add{a0.take(), a1.take()});
    }

    static expr mul(crane::shared_child_slot<expr> a0,
                    crane::shared_child_slot<expr> a1) {
      return expr(Mul{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Lit>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Neg>(&v_mut())) {
        if (!(_alt->a0 && _alt->a0.use_count() == 1)) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Add>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Mul>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Neg>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
        if (auto *_alt = std::get_if<Add>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<Mul>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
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

    expr(const expr &) = default;
    expr &operator=(const expr &) = default;
    expr(expr &&) = default;
    expr &operator=(expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    /// TEST 8: Mixed operations — build outer from expr eval results, then
    /// transform. Cross-type interaction.
    inner expr_to_inner() const {
      const expr *_self = this;

      // Explicit stack for the non-tail recursion of expr_to_inner.
      struct _call {
        const expr *_self;
      };

      struct _after_first_expr_to_inner {
        const expr *b;
      };

      struct _after_second_expr_to_inner {
        inner expr_to_inner_result;
      };

      struct _after_first_expr_to_inner_in_Mul {
        const expr *b;
      };

      struct _after_second_expr_to_inner_in_Mul {
        inner expr_to_inner_result;
      };

      using _frame = std::variant<
          _call, _after_first_expr_to_inner, _after_second_expr_to_inner,
          _after_first_expr_to_inner_in_Mul,
          _after_second_expr_to_inner_in_Mul>;
      inner _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<expr::Lit>(_sv.v())) {
            const auto &[n] = std::get<expr::Lit>(_sv.v());
            _result = inner::inode(inner::ileaf(), n, inner::ileaf());
          } else if (std::holds_alternative<expr::Neg>(_sv.v())) {
            const auto &[a] = std::get<expr::Neg>(_sv.v());
            _stack.emplace_back(_call{a.get()});
          } else if (std::holds_alternative<expr::Add>(_sv.v())) {
            const auto &[a, b] = std::get<expr::Add>(_sv.v());
            _stack.emplace_back(_after_first_expr_to_inner{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[a, b] = std::get<expr::Mul>(_sv.v());
            _stack.emplace_back(_after_first_expr_to_inner_in_Mul{b.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_expr_to_inner>(_popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_expr_to_inner>(_popped));
          _stack.pop_back();
          const expr &b = *b_ptr;
          _stack.emplace_back(_after_second_expr_to_inner{std::move(_result)});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_expr_to_inner>(_popped)) {
          auto [expr_to_inner_result] =
              std::move(std::get<_after_second_expr_to_inner>(_popped));
          _stack.pop_back();
          _result = inner::inode(std::move(expr_to_inner_result), UINT64_C(0),
                                 std::move(_result));
        } else if (std::holds_alternative<_after_first_expr_to_inner_in_Mul>(
                       _popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_expr_to_inner_in_Mul>(_popped));
          _stack.pop_back();
          const expr &b = *b_ptr;
          _stack.emplace_back(
              _after_second_expr_to_inner_in_Mul{std::move(_result)});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [expr_to_inner_result] =
              std::move(std::get<_after_second_expr_to_inner_in_Mul>(_popped));
          _stack.pop_back();
          _result = inner::inode(std::move(expr_to_inner_result), UINT64_C(1),
                                 std::move(_result));
        }
      }
      return _result;
    }

    /// TEST 7: Map over expr tree — rebuild with transformed values.
    expr double_expr() const {
      const expr *_self = this;

      // Explicit stack for the non-tail recursion of double_expr.
      struct _call {
        const expr *_self;
      };

      struct _after_double_expr {};

      struct _after_first_double_expr {
        const expr *b;
      };

      struct _after_second_double_expr {
        expr double_expr_result;
      };

      struct _after_first_double_expr_in_Mul {
        const expr *b;
      };

      struct _after_second_double_expr_in_Mul {
        expr double_expr_result;
      };

      using _frame = std::variant<
          _call, _after_double_expr, _after_first_double_expr,
          _after_second_double_expr, _after_first_double_expr_in_Mul,
          _after_second_double_expr_in_Mul>;
      expr _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<expr::Lit>(_sv.v())) {
            const auto &[n] = std::get<expr::Lit>(_sv.v());
            _result = expr::lit(n * 2);
          } else if (std::holds_alternative<expr::Neg>(_sv.v())) {
            const auto &[a] = std::get<expr::Neg>(_sv.v());
            _stack.emplace_back(_after_double_expr{});
            _stack.emplace_back(_call{a.get()});
          } else if (std::holds_alternative<expr::Add>(_sv.v())) {
            const auto &[a, b] = std::get<expr::Add>(_sv.v());
            _stack.emplace_back(_after_first_double_expr{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[a, b] = std::get<expr::Mul>(_sv.v());
            _stack.emplace_back(_after_first_double_expr_in_Mul{b.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_double_expr>(_popped)) {
          _stack.pop_back();
          _result = expr::neg(std::move(_result));
        } else if (std::holds_alternative<_after_first_double_expr>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_double_expr>(_popped));
          _stack.pop_back();
          const expr &b = *b_ptr;
          _stack.emplace_back(_after_second_double_expr{std::move(_result)});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_double_expr>(_popped)) {
          auto [double_expr_result] =
              std::move(std::get<_after_second_double_expr>(_popped));
          _stack.pop_back();
          _result =
              expr::add(std::move(double_expr_result), std::move(_result));
        } else if (std::holds_alternative<_after_first_double_expr_in_Mul>(
                       _popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_double_expr_in_Mul>(_popped));
          _stack.pop_back();
          const expr &b = *b_ptr;
          _stack.emplace_back(
              _after_second_double_expr_in_Mul{std::move(_result)});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [double_expr_result] =
              std::move(std::get<_after_second_double_expr_in_Mul>(_popped));
          _stack.pop_back();
          _result =
              expr::mul(std::move(double_expr_result), std::move(_result));
        }
      }
      return _result;
    }

    uint64_t eval_expr() const {
      const expr *_self = this;

      // Explicit stack for the non-tail recursion of eval_expr.
      struct _call {
        const expr *_self;
      };

      struct _after_first_eval_expr {
        const expr *b;
      };

      struct _after_second_eval_expr {
        uint64_t eval_expr_result;
      };

      struct _after_first_eval_expr_in_Mul {
        const expr *b;
      };

      struct _after_second_eval_expr_in_Mul {
        uint64_t eval_expr_result;
      };

      using _frame = std::variant<
          _call, _after_first_eval_expr, _after_second_eval_expr,
          _after_first_eval_expr_in_Mul, _after_second_eval_expr_in_Mul>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<expr::Lit>(_sv.v())) {
            const auto &[n] = std::get<expr::Lit>(_sv.v());
            _result = std::move(n);
          } else if (std::holds_alternative<expr::Neg>(_sv.v())) {
            const auto &[a] = std::get<expr::Neg>(_sv.v());
            _stack.emplace_back(_call{a.get()});
          } else if (std::holds_alternative<expr::Add>(_sv.v())) {
            const auto &[a, b] = std::get<expr::Add>(_sv.v());
            _stack.emplace_back(_after_first_eval_expr{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[a, b] = std::get<expr::Mul>(_sv.v());
            _stack.emplace_back(_after_first_eval_expr_in_Mul{b.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_eval_expr>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_eval_expr>(_popped));
          _stack.pop_back();
          const expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval_expr{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_eval_expr>(_popped)) {
          auto [eval_expr_result] =
              std::move(std::get<_after_second_eval_expr>(_popped));
          _stack.pop_back();
          _result = eval_expr_result + _result;
        } else if (std::holds_alternative<_after_first_eval_expr_in_Mul>(
                       _popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_eval_expr_in_Mul>(_popped));
          _stack.pop_back();
          const expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval_expr_in_Mul{_result});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [eval_expr_result] =
              std::move(std::get<_after_second_eval_expr_in_Mul>(_popped));
          _stack.pop_back();
          _result = eval_expr_result * _result;
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1, typename F2, typename F3>
    P expr_rec(F0 &&f, F1 &&f0, F2 &&f1, F3 &&f2) const {
      return this->template expr_rect<P>(f, f0, f1, f2);
    }

    template <typename P, typename F0, typename F1, typename F2, typename F3>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P expr_rect(F0 &&f, F1 &&f0, F2 &&f1, F3 &&f2) const {
      const expr *_self = this;

      // Explicit stack for the non-tail recursion of expr_rect.
      struct _call {
        const expr *_self;
      };

      struct _after_expr_rect {
        std::shared_ptr<expr> e0;
      };

      struct _after_first_expr_rect {
        std::shared_ptr<expr> e0;
        const expr *e1;
      };

      struct _after_second_expr_rect {
        std::shared_ptr<expr> e0;
        const expr *e1;
        P expr_rect_result;
      };

      struct _after_first_expr_rect_in_Mul {
        std::shared_ptr<expr> e0;
        const expr *e1;
      };

      struct _after_second_expr_rect_in_Mul {
        std::shared_ptr<expr> e0;
        const expr *e1;
        P expr_rect_result;
      };

      using _frame =
          std::variant<_call, _after_expr_rect, _after_first_expr_rect,
                       _after_second_expr_rect, _after_first_expr_rect_in_Mul,
                       _after_second_expr_rect_in_Mul>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<expr::Lit>(_sv.v())) {
            const auto &[n] = std::get<expr::Lit>(_sv.v());
            _result = f(n);
          } else if (std::holds_alternative<expr::Neg>(_sv.v())) {
            const auto &[e0] = std::get<expr::Neg>(_sv.v());
            _stack.emplace_back(_after_expr_rect{e0});
            _stack.emplace_back(_call{e0.get()});
          } else if (std::holds_alternative<expr::Add>(_sv.v())) {
            const auto &[e0, e1] = std::get<expr::Add>(_sv.v());
            _stack.emplace_back(_after_first_expr_rect{e0, e1.get()});
            _stack.emplace_back(_call{e0.get()});
          } else {
            const auto &[e0, e1] = std::get<expr::Mul>(_sv.v());
            _stack.emplace_back(_after_first_expr_rect_in_Mul{e0, e1.get()});
            _stack.emplace_back(_call{e0.get()});
          }
        } else if (std::holds_alternative<_after_expr_rect>(_popped)) {
          auto [e0] = std::move(std::get<_after_expr_rect>(_popped));
          _stack.pop_back();
          _result = f0(*e0, std::move(_result));
        } else if (std::holds_alternative<_after_first_expr_rect>(_popped)) {
          auto [e0, e1_ptr] =
              std::move(std::get<_after_first_expr_rect>(_popped));
          _stack.pop_back();
          const expr &e1 = *e1_ptr;
          _stack.emplace_back(
              _after_second_expr_rect{std::move(e0), &e1, std::move(_result)});
          _stack.emplace_back(_call{e1_ptr});
        } else if (std::holds_alternative<_after_second_expr_rect>(_popped)) {
          auto [e0, e1_ptr, expr_rect_result] =
              std::move(std::get<_after_second_expr_rect>(_popped));
          _stack.pop_back();
          const expr &e1 = *e1_ptr;
          _result =
              f1(*e0, std::move(expr_rect_result), e1, std::move(_result));
        } else if (std::holds_alternative<_after_first_expr_rect_in_Mul>(
                       _popped)) {
          auto [e0, e1_ptr] =
              std::move(std::get<_after_first_expr_rect_in_Mul>(_popped));
          _stack.pop_back();
          const expr &e1 = *e1_ptr;
          _stack.emplace_back(
              _after_second_expr_rect_in_Mul{std::move(e0), &e1,
                                             std::move(_result)});
          _stack.emplace_back(_call{e1_ptr});
        } else {
          auto [e0, e1_ptr, expr_rect_result] =
              std::move(std::get<_after_second_expr_rect_in_Mul>(_popped));
          _stack.pop_back();
          const expr &e1 = *e1_ptr;
          _result =
              f2(*e0, std::move(expr_rect_result), e1, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// A three-child tree.
  struct tree3 {
    // TYPES
    struct T3Leaf {};

    struct T3Node {
      std::shared_ptr<tree3> a0;
      std::shared_ptr<tree3> a1;
      std::shared_ptr<tree3> a2;
      uint64_t a3;
    };

    using variant_t = std::variant<T3Leaf, T3Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree3() {}

    explicit tree3(T3Leaf _v) : v_(_v) {}

    explicit tree3(T3Node _v) : v_(std::move(_v)) {}

    static tree3 t3leaf() { return tree3(T3Leaf{}); }

    static tree3 t3node(crane::shared_child_slot<tree3> a0,
                        crane::shared_child_slot<tree3> a1,
                        crane::shared_child_slot<tree3> a2, uint64_t a3) {
      return tree3(T3Node{a0.take(), a1.take(), a2.take(), a3});
    }

    // MANIPULATORS
    ~tree3() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<T3Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<T3Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree3>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<T3Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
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

    tree3(const tree3 &) = default;
    tree3 &operator=(const tree3 &) = default;
    tree3(tree3 &&) = default;
    tree3 &operator=(tree3 &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t tree3_sum() const {
      const tree3 *_self = this;

      // Explicit stack for the non-tail recursion of tree3_sum.
      struct _call {
        const tree3 *_self;
      };

      struct _after_first_tree3_sum {
        const tree3 *b;
        const tree3 *c;
        uint64_t v;
      };

      struct _after_second_tree3_sum {
        const tree3 *c;
        uint64_t v;
        uint64_t tree3_sum_result;
      };

      struct _after_third_tree3_sum {
        uint64_t v;
        uint64_t tree3_sum_result_0;
        uint64_t tree3_sum_result_1;
      };

      using _frame =
          std::variant<_call, _after_first_tree3_sum, _after_second_tree3_sum,
                       _after_third_tree3_sum>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree3::T3Leaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[a, b, c, v] = std::get<tree3::T3Node>(_sv.v());
            _stack.emplace_back(_after_first_tree3_sum{b.get(), c.get(), v});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_tree3_sum>(_popped)) {
          auto [b_ptr, c_ptr, v] =
              std::move(std::get<_after_first_tree3_sum>(_popped));
          _stack.pop_back();
          const tree3 &b = *b_ptr;
          const tree3 &c = *c_ptr;
          _stack.emplace_back(_after_second_tree3_sum{&c, v, _result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_tree3_sum>(_popped)) {
          auto [c_ptr, v, tree3_sum_result] =
              std::move(std::get<_after_second_tree3_sum>(_popped));
          _stack.pop_back();
          const tree3 &c = *c_ptr;
          _stack.emplace_back(
              _after_third_tree3_sum{v, tree3_sum_result, _result});
          _stack.emplace_back(_call{c_ptr});
        } else {
          auto [v, tree3_sum_result_0, tree3_sum_result_1] =
              std::move(std::get<_after_third_tree3_sum>(_popped));
          _stack.pop_back();
          _result = tree3_sum_result_0 + tree3_sum_result_1 + _result + v;
        }
      }
      return _result;
    }

    template <typename P, typename F1> P tree3_rec(P f, F1 &&f0) const {
      return this->template tree3_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P tree3_rect(P f, F1 &&f0) const {
      const tree3 *_self = this;

      // Explicit stack for the non-tail recursion of tree3_rect.
      struct _call {
        const tree3 *_self;
      };

      struct _after_first_tree3_rect {
        std::shared_ptr<tree3> t0;
        const tree3 *t1;
        const tree3 *t2;
        uint64_t n;
      };

      struct _after_second_tree3_rect {
        std::shared_ptr<tree3> t0;
        const tree3 *t1;
        const tree3 *t2;
        uint64_t n;
        P tree3_rect_result;
      };

      struct _after_third_tree3_rect {
        std::shared_ptr<tree3> t0;
        const tree3 *t1;
        const tree3 *t2;
        uint64_t n;
        P tree3_rect_result_0;
        P tree3_rect_result_1;
      };

      using _frame =
          std::variant<_call, _after_first_tree3_rect, _after_second_tree3_rect,
                       _after_third_tree3_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<tree3::T3Leaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[t0, t1, t2, n] = std::get<tree3::T3Node>(_sv.v());
            _stack.emplace_back(
                _after_first_tree3_rect{t0, t1.get(), t2.get(), n});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (std::holds_alternative<_after_first_tree3_rect>(_popped)) {
          auto [t0, t1_ptr, t2_ptr, n] =
              std::move(std::get<_after_first_tree3_rect>(_popped));
          _stack.pop_back();
          const tree3 &t1 = *t1_ptr;
          const tree3 &t2 = *t2_ptr;
          _stack.emplace_back(_after_second_tree3_rect{std::move(t0), &t1, &t2,
                                                       n, std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else if (std::holds_alternative<_after_second_tree3_rect>(_popped)) {
          auto [t0, t1_ptr, t2_ptr, n, tree3_rect_result] =
              std::move(std::get<_after_second_tree3_rect>(_popped));
          _stack.pop_back();
          const tree3 &t1 = *t1_ptr;
          const tree3 &t2 = *t2_ptr;
          _stack.emplace_back(_after_third_tree3_rect{
              std::move(t0), &t1, &t2, n, std::move(tree3_rect_result),
              std::move(_result)});
          _stack.emplace_back(_call{t2_ptr});
        } else {
          auto [t0, t1_ptr, t2_ptr, n, tree3_rect_result_0,
                tree3_rect_result_1] =
              std::move(std::get<_after_third_tree3_rect>(_popped));
          _stack.pop_back();
          const tree3 &t1 = *t1_ptr;
          const tree3 &t2 = *t2_ptr;
          _result =
              f0(*t0, std::move(tree3_rect_result_0), t1,
                 std::move(tree3_rect_result_1), t2, std::move(_result), n);
        }
      }
      return _result;
    }
  };

  /// TEST 1: Build and sum an outer tree with inner tree values. Tests nested
  /// value-type clone/destructor interaction.
  static inline const uint64_t test_outer_basic = []() {
    outer o = outer::onode(
        outer::onode(outer::oleaf(),
                     inner::inode(inner::ileaf(), UINT64_C(10), inner::ileaf()),
                     outer::oleaf()),
        inner::inode(inner::inode(inner::ileaf(), UINT64_C(1), inner::ileaf()),
                     UINT64_C(2),
                     inner::inode(inner::ileaf(), UINT64_C(3), inner::ileaf())),
        outer::onode(outer::oleaf(),
                     inner::inode(inner::ileaf(), UINT64_C(20), inner::ileaf()),
                     outer::oleaf()));
    return o.outer_sum();
  }();
  /// TEST 2: Dup pattern — use inner tree twice in outer construction.
  static outer dup_inner(const inner &i);
  static inline const uint64_t test_dup_inner = []() {
    inner i = inner::inode(
        inner::inode(inner::ileaf(), UINT64_C(5), inner::ileaf()), UINT64_C(10),
        inner::inode(inner::ileaf(), UINT64_C(15), inner::ileaf()));
    return dup_inner(i).outer_sum();
  }();
  static inline const uint64_t test_transform = []() {
    outer o =
        outer::onode(outer::oleaf(),
                     inner::inode(inner::ileaf(), UINT64_C(5), inner::ileaf()),
                     outer::onode(outer::oleaf(),
                                  inner::inode(inner::ileaf(), UINT64_C(10),
                                               inner::ileaf()),
                                  outer::oleaf()));
    return o.transform_outer().outer_sum();
  }();
  /// TEST 4: Build and evaluate a complex expression tree.
  static inline const uint64_t test_expr = []() {
    expr e = expr::add(
        expr::mul(expr::add(expr::lit(UINT64_C(2)), expr::lit(UINT64_C(3))),
                  expr::lit(UINT64_C(4))),
        expr::neg(expr::add(expr::lit(UINT64_C(10)), expr::lit(UINT64_C(5)))));
    return e.eval_expr();
  }();
  /// TEST 5: Deep 3-child tree to stress clone/destructor.
  static tree3 build_tree3(uint64_t n);
  static inline const uint64_t test_tree3 = build_tree3(4).tree3_sum();
  static inline const uint64_t test_dup_outer = []() {
    outer o =
        outer::onode(outer::oleaf(),
                     inner::inode(inner::ileaf(), UINT64_C(42), inner::ileaf()),
                     outer::oleaf());
    std::pair<outer, outer> p = o.dup_outer();
    return std::move(p.first).outer_sum() + std::move(p.second).outer_sum();
  }();
  static inline const uint64_t test_double_expr =
      expr::add(expr::lit(UINT64_C(5)),
                expr::mul(expr::lit(UINT64_C(3)),
                          expr::lit(UINT64_C(7))))
          .double_expr().eval_expr();
  static inline const uint64_t test_cross_type = []() {
    expr e =
        expr::add(expr::lit(UINT64_C(5)),
                  expr::mul(expr::lit(UINT64_C(3)), expr::lit(UINT64_C(7))));
    inner i = e.expr_to_inner();
    outer o = outer::onode(outer::oleaf(), i, outer::oleaf());
    return o.outer_sum() + i.inner_sum();
  }();
};
