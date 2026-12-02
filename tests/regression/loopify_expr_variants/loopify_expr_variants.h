#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = l1.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct ListDef {
  template <typename A> static List<A> repeat(const A &x, uint64_t n);
};

struct LoopifyExprVariants {
  struct cond_expr {
    // TYPES
    struct Lit {
      uint64_t a0;
    };

    struct Add {
      std::shared_ptr<cond_expr> a0;
      std::shared_ptr<cond_expr> a1;
    };

    struct Cond {
      std::shared_ptr<cond_expr> a0;
      std::shared_ptr<cond_expr> a1;
      std::shared_ptr<cond_expr> a2;
    };

    using variant_t = std::variant<Lit, Add, Cond>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    cond_expr() {}

    explicit cond_expr(Lit _v) : v_(std::move(_v)) {}

    explicit cond_expr(Add _v) : v_(std::move(_v)) {}

    explicit cond_expr(Cond _v) : v_(std::move(_v)) {}

    static cond_expr lit(uint64_t a0) { return cond_expr(Lit{a0}); }

    static cond_expr add(crane::shared_child_slot<cond_expr> a0,
                         crane::shared_child_slot<cond_expr> a1) {
      return cond_expr(Add{a0.take(), a1.take()});
    }

    static cond_expr cond(crane::shared_child_slot<cond_expr> a0,
                          crane::shared_child_slot<cond_expr> a1,
                          crane::shared_child_slot<cond_expr> a2) {
      return cond_expr(Cond{a0.take(), a1.take(), a2.take()});
    }

    // MANIPULATORS
    ~cond_expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Lit>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Add>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Cond>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<cond_expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Add>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<Cond>(&_v)) {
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

    cond_expr(const cond_expr &) = default;
    cond_expr &operator=(const cond_expr &) = default;
    cond_expr(cond_expr &&) = default;
    cond_expr &operator=(cond_expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t size_cond() const {
      const cond_expr *_self = this;

      // Explicit stack for the non-tail recursion of size_cond.
      struct _call {
        const cond_expr *_self;
      };

      struct _after_first_size_cond {
        const cond_expr *b;
      };

      struct _after_second_size_cond {
        uint64_t size_cond_result;
      };

      struct _after_first_size_cond_in_Cond {
        const cond_expr *t;
        const cond_expr *e0;
      };

      struct _after_second_size_cond_in_Cond {
        const cond_expr *e0;
        uint64_t size_cond_result;
      };

      struct _after_third_size_cond {
        uint64_t size_cond_result_0;
        uint64_t size_cond_result_1;
      };

      using _frame =
          std::variant<_call, _after_first_size_cond, _after_second_size_cond,
                       _after_first_size_cond_in_Cond,
                       _after_second_size_cond_in_Cond, _after_third_size_cond>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<cond_expr::Lit>(_sv.v())) {
            _result = 1;
          } else if (std::holds_alternative<cond_expr::Add>(_sv.v())) {
            const auto &[a, b] = std::get<cond_expr::Add>(_sv.v());
            _stack.emplace_back(_after_first_size_cond{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[c, t, e0] = std::get<cond_expr::Cond>(_sv.v());
            _stack.emplace_back(
                _after_first_size_cond_in_Cond{t.get(), e0.get()});
            _stack.emplace_back(_call{c.get()});
          }
        } else if (std::holds_alternative<_after_first_size_cond>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_size_cond>(_popped));
          _stack.pop_back();
          const cond_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_size_cond{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_size_cond>(_popped)) {
          auto [size_cond_result] =
              std::move(std::get<_after_second_size_cond>(_popped));
          _stack.pop_back();
          _result = UINT64_C(1) + size_cond_result + _result;
        } else if (std::holds_alternative<_after_first_size_cond_in_Cond>(
                       _popped)) {
          auto [t_ptr, e0_ptr] =
              std::move(std::get<_after_first_size_cond_in_Cond>(_popped));
          _stack.pop_back();
          const cond_expr &t = *t_ptr;
          const cond_expr &e0 = *e0_ptr;
          _stack.emplace_back(_after_second_size_cond_in_Cond{&e0, _result});
          _stack.emplace_back(_call{t_ptr});
        } else if (std::holds_alternative<_after_second_size_cond_in_Cond>(
                       _popped)) {
          auto [e0_ptr, size_cond_result] =
              std::move(std::get<_after_second_size_cond_in_Cond>(_popped));
          _stack.pop_back();
          const cond_expr &e0 = *e0_ptr;
          _stack.emplace_back(_after_third_size_cond{size_cond_result,
                                                     _result});
          _stack.emplace_back(_call{e0_ptr});
        } else {
          auto [size_cond_result_0, size_cond_result_1] =
              std::move(std::get<_after_third_size_cond>(_popped));
          _stack.pop_back();
          _result =
              UINT64_C(1) + size_cond_result_0 + size_cond_result_1 + _result;
        }
      }
      return _result;
    }

    uint64_t eval_cond() const {
      const cond_expr *_self = this;

      // Explicit stack for the non-tail recursion of eval_cond.
      struct _call {
        const cond_expr *_self;
      };

      struct _after_first_eval_cond {
        const cond_expr *b;
      };

      struct _after_second_eval_cond {
        uint64_t eval_cond_result;
      };

      struct _after_first_eval_cond_in_Cond {
        const cond_expr *then_;
        const cond_expr *else_;
      };

      using _frame =
          std::variant<_call, _after_first_eval_cond, _after_second_eval_cond,
                       _after_first_eval_cond_in_Cond>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<cond_expr::Lit>(_sv.v())) {
            const auto &[n] = std::get<cond_expr::Lit>(_sv.v());
            _result = std::move(n);
          } else if (std::holds_alternative<cond_expr::Add>(_sv.v())) {
            const auto &[a, b] = std::get<cond_expr::Add>(_sv.v());
            _stack.emplace_back(_after_first_eval_cond{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[cond, then_, else_] =
                std::get<cond_expr::Cond>(_sv.v());
            _stack.emplace_back(
                _after_first_eval_cond_in_Cond{then_.get(), else_.get()});
            _stack.emplace_back(_call{cond.get()});
          }
        } else if (std::holds_alternative<_after_first_eval_cond>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_eval_cond>(_popped));
          _stack.pop_back();
          const cond_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval_cond{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_eval_cond>(_popped)) {
          auto [eval_cond_result] =
              std::move(std::get<_after_second_eval_cond>(_popped));
          _stack.pop_back();
          _result = eval_cond_result + _result;
        } else {
          auto [then_ptr_, else_ptr_] =
              std::move(std::get<_after_first_eval_cond_in_Cond>(_popped));
          _stack.pop_back();
          const cond_expr &then_ = *then_ptr_;
          const cond_expr &else_ = *else_ptr_;
          if (0 < _result) {
            _stack.emplace_back(_call{then_ptr_});
          } else {
            _stack.emplace_back(_call{else_ptr_});
          }
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1, typename F2>
    P cond_expr_rec(F0 &&f, F1 &&f0, F2 &&f1) const {
      return this->template cond_expr_rect<P>(f, f0, f1);
    }

    template <typename P, typename F0, typename F1, typename F2>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P cond_expr_rect(F0 &&f, F1 &&f0, F2 &&f1) const {
      const cond_expr *_self = this;

      // Explicit stack for the non-tail recursion of cond_expr_rect.
      struct _call {
        const cond_expr *_self;
      };

      struct _after_first_cond_expr_rect {
        std::shared_ptr<cond_expr> c0;
        const cond_expr *c1;
      };

      struct _after_second_cond_expr_rect {
        std::shared_ptr<cond_expr> c0;
        const cond_expr *c1;
        P cond_expr_rect_result;
      };

      struct _after_first_cond_expr_rect_in_Cond {
        std::shared_ptr<cond_expr> c0;
        const cond_expr *c1;
        const cond_expr *c2;
      };

      struct _after_second_cond_expr_rect_in_Cond {
        std::shared_ptr<cond_expr> c0;
        const cond_expr *c1;
        const cond_expr *c2;
        P cond_expr_rect_result;
      };

      struct _after_third_cond_expr_rect {
        std::shared_ptr<cond_expr> c0;
        const cond_expr *c1;
        const cond_expr *c2;
        P cond_expr_rect_result_0;
        P cond_expr_rect_result_1;
      };

      using _frame = std::variant<
          _call, _after_first_cond_expr_rect, _after_second_cond_expr_rect,
          _after_first_cond_expr_rect_in_Cond,
          _after_second_cond_expr_rect_in_Cond, _after_third_cond_expr_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<cond_expr::Lit>(_sv.v())) {
            const auto &[n] = std::get<cond_expr::Lit>(_sv.v());
            _result = f(n);
          } else if (std::holds_alternative<cond_expr::Add>(_sv.v())) {
            const auto &[c0, c1] = std::get<cond_expr::Add>(_sv.v());
            _stack.emplace_back(_after_first_cond_expr_rect{c0, c1.get()});
            _stack.emplace_back(_call{c0.get()});
          } else {
            const auto &[c0, c1, c2] = std::get<cond_expr::Cond>(_sv.v());
            _stack.emplace_back(
                _after_first_cond_expr_rect_in_Cond{c0, c1.get(), c2.get()});
            _stack.emplace_back(_call{c0.get()});
          }
        } else if (std::holds_alternative<_after_first_cond_expr_rect>(_popped)) {
          auto [c0, c1_ptr] =
              std::move(std::get<_after_first_cond_expr_rect>(_popped));
          _stack.pop_back();
          const cond_expr &c1 = *c1_ptr;
          _stack.emplace_back(_after_second_cond_expr_rect{std::move(c0), &c1,
                                                           std::move(_result)});
          _stack.emplace_back(_call{c1_ptr});
        } else if (
                std::holds_alternative<_after_second_cond_expr_rect>(_popped)) {
          auto [c0, c1_ptr, cond_expr_rect_result] =
              std::move(std::get<_after_second_cond_expr_rect>(_popped));
          _stack.pop_back();
          const cond_expr &c1 = *c1_ptr;
          _result =
              f0(*c0, std::move(cond_expr_rect_result), c1, std::move(_result));
        } else if (std::holds_alternative<_after_first_cond_expr_rect_in_Cond>(
                       _popped)) {
          auto [c0, c1_ptr, c2_ptr] =
              std::move(std::get<_after_first_cond_expr_rect_in_Cond>(_popped));
          _stack.pop_back();
          const cond_expr &c1 = *c1_ptr;
          const cond_expr &c2 = *c2_ptr;
          _stack.emplace_back(_after_second_cond_expr_rect_in_Cond{
              std::move(c0), &c1, &c2, std::move(_result)});
          _stack.emplace_back(_call{c1_ptr});
        } else if (std::holds_alternative<_after_second_cond_expr_rect_in_Cond>(
                       _popped)) {
          auto [c0, c1_ptr, c2_ptr, cond_expr_rect_result] = std::move(
              std::get<_after_second_cond_expr_rect_in_Cond>(_popped));
          _stack.pop_back();
          const cond_expr &c1 = *c1_ptr;
          const cond_expr &c2 = *c2_ptr;
          _stack.emplace_back(_after_third_cond_expr_rect{
              std::move(c0), &c1, &c2, std::move(cond_expr_rect_result),
              std::move(_result)});
          _stack.emplace_back(_call{c2_ptr});
        } else {
          auto [c0, c1_ptr, c2_ptr, cond_expr_rect_result_0,
                cond_expr_rect_result_1] =
              std::move(std::get<_after_third_cond_expr_rect>(_popped));
          _stack.pop_back();
          const cond_expr &c1 = *c1_ptr;
          const cond_expr &c2 = *c2_ptr;
          _result =
              f1(*c0, std::move(cond_expr_rect_result_0), c1,
                 std::move(cond_expr_rect_result_1), c2, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct arith_expr {
    // TYPES
    struct ANum {
      uint64_t a0;
    };

    struct AAdd {
      std::shared_ptr<arith_expr> a0;
      std::shared_ptr<arith_expr> a1;
    };

    struct AMul {
      std::shared_ptr<arith_expr> a0;
      std::shared_ptr<arith_expr> a1;
    };

    struct ADiv {
      std::shared_ptr<arith_expr> a0;
      std::shared_ptr<arith_expr> a1;
    };

    using variant_t = std::variant<ANum, AAdd, AMul, ADiv>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    arith_expr() {}

    explicit arith_expr(ANum _v) : v_(std::move(_v)) {}

    explicit arith_expr(AAdd _v) : v_(std::move(_v)) {}

    explicit arith_expr(AMul _v) : v_(std::move(_v)) {}

    explicit arith_expr(ADiv _v) : v_(std::move(_v)) {}

    static arith_expr anum(uint64_t a0) { return arith_expr(ANum{a0}); }

    static arith_expr aadd(crane::shared_child_slot<arith_expr> a0,
                           crane::shared_child_slot<arith_expr> a1) {
      return arith_expr(AAdd{a0.take(), a1.take()});
    }

    static arith_expr amul(crane::shared_child_slot<arith_expr> a0,
                           crane::shared_child_slot<arith_expr> a1) {
      return arith_expr(AMul{a0.take(), a1.take()});
    }

    static arith_expr adiv(crane::shared_child_slot<arith_expr> a0,
                           crane::shared_child_slot<arith_expr> a1) {
      return arith_expr(ADiv{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~arith_expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<ANum>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<AAdd>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<AMul>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<ADiv>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<arith_expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<AAdd>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<AMul>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<ADiv>(&_v)) {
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

    arith_expr(const arith_expr &) = default;
    arith_expr &operator=(const arith_expr &) = default;
    arith_expr(arith_expr &&) = default;
    arith_expr &operator=(arith_expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t count_ops() const {
      const arith_expr *_self = this;

      // Explicit stack for the non-tail recursion of count_ops.
      struct _call {
        const arith_expr *_self;
      };

      struct _after_first_count_ops {
        const arith_expr *b;
      };

      struct _after_second_count_ops {
        uint64_t count_ops_result;
      };

      struct _after_first_count_ops_in_AMul {
        const arith_expr *b;
      };

      struct _after_second_count_ops_in_AMul {
        uint64_t count_ops_result;
      };

      struct _after_first_count_ops_in_ADiv {
        const arith_expr *b;
      };

      struct _after_second_count_ops_in_ADiv {
        uint64_t count_ops_result;
      };

      using _frame = std::variant<
          _call, _after_first_count_ops, _after_second_count_ops,
          _after_first_count_ops_in_AMul, _after_second_count_ops_in_AMul,
          _after_first_count_ops_in_ADiv, _after_second_count_ops_in_ADiv>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<arith_expr::ANum>(_sv.v())) {
            _result = 0;
          } else if (std::holds_alternative<arith_expr::AAdd>(_sv.v())) {
            const auto &[a, b] = std::get<arith_expr::AAdd>(_sv.v());
            _stack.emplace_back(_after_first_count_ops{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else if (std::holds_alternative<arith_expr::AMul>(_sv.v())) {
            const auto &[a, b] = std::get<arith_expr::AMul>(_sv.v());
            _stack.emplace_back(_after_first_count_ops_in_AMul{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[a, b] = std::get<arith_expr::ADiv>(_sv.v());
            _stack.emplace_back(_after_first_count_ops_in_ADiv{b.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_count_ops>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_count_ops>(_popped));
          _stack.pop_back();
          const arith_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_count_ops{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_count_ops>(_popped)) {
          auto [count_ops_result] =
              std::move(std::get<_after_second_count_ops>(_popped));
          _stack.pop_back();
          _result = UINT64_C(1) + count_ops_result + _result;
        } else if (std::holds_alternative<_after_first_count_ops_in_AMul>(
                       _popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_count_ops_in_AMul>(_popped));
          _stack.pop_back();
          const arith_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_count_ops_in_AMul{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_count_ops_in_AMul>(
                       _popped)) {
          auto [count_ops_result] =
              std::move(std::get<_after_second_count_ops_in_AMul>(_popped));
          _stack.pop_back();
          _result = UINT64_C(1) + count_ops_result + _result;
        } else if (std::holds_alternative<_after_first_count_ops_in_ADiv>(
                       _popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_count_ops_in_ADiv>(_popped));
          _stack.pop_back();
          const arith_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_count_ops_in_ADiv{_result});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [count_ops_result] =
              std::move(std::get<_after_second_count_ops_in_ADiv>(_popped));
          _stack.pop_back();
          _result = UINT64_C(1) + count_ops_result + _result;
        }
      }
      return _result;
    }

    uint64_t eval_arith() const {
      const arith_expr *_self = this;

      // Explicit stack for the non-tail recursion of eval_arith.
      struct _call {
        const arith_expr *_self;
      };

      struct _after_first_eval_arith {
        const arith_expr *b;
      };

      struct _after_second_eval_arith {
        uint64_t eval_arith_result;
      };

      struct _after_first_eval_arith_in_AMul {
        const arith_expr *b;
      };

      struct _after_second_eval_arith_in_AMul {
        uint64_t eval_arith_result;
      };

      struct _after_first_eval_arith_in_ADiv {
        const arith_expr *a;
      };

      struct _after_second_eval_arith_in_S {
        uint64_t n;
      };

      using _frame = std::variant<
          _call, _after_first_eval_arith, _after_second_eval_arith,
          _after_first_eval_arith_in_AMul, _after_second_eval_arith_in_AMul,
          _after_first_eval_arith_in_ADiv, _after_second_eval_arith_in_S>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<arith_expr::ANum>(_sv.v())) {
            const auto &[n] = std::get<arith_expr::ANum>(_sv.v());
            _result = std::move(n);
          } else if (std::holds_alternative<arith_expr::AAdd>(_sv.v())) {
            const auto &[a, b] = std::get<arith_expr::AAdd>(_sv.v());
            _stack.emplace_back(_after_first_eval_arith{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else if (std::holds_alternative<arith_expr::AMul>(_sv.v())) {
            const auto &[a, b] = std::get<arith_expr::AMul>(_sv.v());
            _stack.emplace_back(_after_first_eval_arith_in_AMul{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[a, b] = std::get<arith_expr::ADiv>(_sv.v());
            _stack.emplace_back(_after_first_eval_arith_in_ADiv{a.get()});
            _stack.emplace_back(_call{b.get()});
          }
        } else if (std::holds_alternative<_after_first_eval_arith>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_eval_arith>(_popped));
          _stack.pop_back();
          const arith_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval_arith{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_eval_arith>(_popped)) {
          auto [eval_arith_result] =
              std::move(std::get<_after_second_eval_arith>(_popped));
          _stack.pop_back();
          _result = eval_arith_result + _result;
        } else if (std::holds_alternative<_after_first_eval_arith_in_AMul>(
                       _popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_eval_arith_in_AMul>(_popped));
          _stack.pop_back();
          const arith_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval_arith_in_AMul{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_eval_arith_in_AMul>(
                       _popped)) {
          auto [eval_arith_result] =
              std::move(std::get<_after_second_eval_arith_in_AMul>(_popped));
          _stack.pop_back();
          _result = eval_arith_result * _result;
        } else if (std::holds_alternative<_after_first_eval_arith_in_ADiv>(
                       _popped)) {
          auto [a_ptr] =
              std::move(std::get<_after_first_eval_arith_in_ADiv>(_popped));
          _stack.pop_back();
          const arith_expr &a = *a_ptr;
          uint64_t _tmp6 = _result;
          if (_tmp6 == 0) {
            _result = 0;
          } else {
            uint64_t n = _tmp6 - 1;
            _stack.emplace_back(_after_second_eval_arith_in_S{n});
            _stack.emplace_back(_call{a_ptr});
          }
        } else {
          auto [n] =
              std::move(std::get<_after_second_eval_arith_in_S>(_popped));
          _stack.pop_back();
          auto _once1 = n + 1;
          _result = (_once1 != 0 ? _result / _once1 : 0);
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1, typename F2, typename F3>
    P arith_expr_rec(F0 &&f, F1 &&f0, F2 &&f1, F3 &&f2) const {
      return this->template arith_expr_rect<P>(f, f0, f1, f2);
    }

    template <typename P, typename F0, typename F1, typename F2, typename F3>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P arith_expr_rect(F0 &&f, F1 &&f0, F2 &&f1, F3 &&f2) const {
      const arith_expr *_self = this;

      // Explicit stack for the non-tail recursion of arith_expr_rect.
      struct _call {
        const arith_expr *_self;
      };

      struct _after_first_arith_expr_rect {
        std::shared_ptr<arith_expr> a0;
        const arith_expr *a1;
      };

      struct _after_second_arith_expr_rect {
        std::shared_ptr<arith_expr> a0;
        const arith_expr *a1;
        P arith_expr_rect_result;
      };

      struct _after_first_arith_expr_rect_in_AMul {
        std::shared_ptr<arith_expr> a0;
        const arith_expr *a1;
      };

      struct _after_second_arith_expr_rect_in_AMul {
        std::shared_ptr<arith_expr> a0;
        const arith_expr *a1;
        P arith_expr_rect_result;
      };

      struct _after_first_arith_expr_rect_in_ADiv {
        std::shared_ptr<arith_expr> a0;
        const arith_expr *a1;
      };

      struct _after_second_arith_expr_rect_in_ADiv {
        std::shared_ptr<arith_expr> a0;
        const arith_expr *a1;
        P arith_expr_rect_result;
      };

      using _frame = std::variant<_call, _after_first_arith_expr_rect,
                                  _after_second_arith_expr_rect,
                                  _after_first_arith_expr_rect_in_AMul,
                                  _after_second_arith_expr_rect_in_AMul,
                                  _after_first_arith_expr_rect_in_ADiv,
                                  _after_second_arith_expr_rect_in_ADiv>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<arith_expr::ANum>(_sv.v())) {
            const auto &[n] = std::get<arith_expr::ANum>(_sv.v());
            _result = f(n);
          } else if (std::holds_alternative<arith_expr::AAdd>(_sv.v())) {
            const auto &[a0, a1] = std::get<arith_expr::AAdd>(_sv.v());
            _stack.emplace_back(_after_first_arith_expr_rect{a0, a1.get()});
            _stack.emplace_back(_call{a0.get()});
          } else if (std::holds_alternative<arith_expr::AMul>(_sv.v())) {
            const auto &[a0, a1] = std::get<arith_expr::AMul>(_sv.v());
            _stack.emplace_back(
                _after_first_arith_expr_rect_in_AMul{a0, a1.get()});
            _stack.emplace_back(_call{a0.get()});
          } else {
            const auto &[a0, a1] = std::get<arith_expr::ADiv>(_sv.v());
            _stack.emplace_back(
                _after_first_arith_expr_rect_in_ADiv{a0, a1.get()});
            _stack.emplace_back(_call{a0.get()});
          }
        } else if (
                std::holds_alternative<_after_first_arith_expr_rect>(_popped)) {
          auto [a0, a1_ptr] =
              std::move(std::get<_after_first_arith_expr_rect>(_popped));
          _stack.pop_back();
          const arith_expr &a1 = *a1_ptr;
          _stack.emplace_back(_after_second_arith_expr_rect{std::move(a0), &a1,
                                                            std::move(_result)});
          _stack.emplace_back(_call{a1_ptr});
        } else if (
                std::holds_alternative<_after_second_arith_expr_rect>(_popped)) {
          auto [a0, a1_ptr, arith_expr_rect_result] =
              std::move(std::get<_after_second_arith_expr_rect>(_popped));
          _stack.pop_back();
          const arith_expr &a1 = *a1_ptr;
          _result = f0(*a0, std::move(arith_expr_rect_result), a1,
                       std::move(_result));
        } else if (std::holds_alternative<_after_first_arith_expr_rect_in_AMul>(
                       _popped)) {
          auto [a0, a1_ptr] = std::move(
              std::get<_after_first_arith_expr_rect_in_AMul>(_popped));
          _stack.pop_back();
          const arith_expr &a1 = *a1_ptr;
          _stack.emplace_back(_after_second_arith_expr_rect_in_AMul{
              std::move(a0), &a1, std::move(_result)});
          _stack.emplace_back(_call{a1_ptr});
        } else if (
                std::holds_alternative<_after_second_arith_expr_rect_in_AMul>(
                    _popped)) {
          auto [a0, a1_ptr, arith_expr_rect_result] = std::move(
              std::get<_after_second_arith_expr_rect_in_AMul>(_popped));
          _stack.pop_back();
          const arith_expr &a1 = *a1_ptr;
          _result = f1(*a0, std::move(arith_expr_rect_result), a1,
                       std::move(_result));
        } else if (std::holds_alternative<_after_first_arith_expr_rect_in_ADiv>(
                       _popped)) {
          auto [a0, a1_ptr] = std::move(
              std::get<_after_first_arith_expr_rect_in_ADiv>(_popped));
          _stack.pop_back();
          const arith_expr &a1 = *a1_ptr;
          _stack.emplace_back(_after_second_arith_expr_rect_in_ADiv{
              std::move(a0), &a1, std::move(_result)});
          _stack.emplace_back(_call{a1_ptr});
        } else {
          auto [a0, a1_ptr, arith_expr_rect_result] = std::move(
              std::get<_after_second_arith_expr_rect_in_ADiv>(_popped));
          _stack.pop_back();
          const arith_expr &a1 = *a1_ptr;
          _result = f2(*a0, std::move(arith_expr_rect_result), a1,
                       std::move(_result));
        }
      }
      return _result;
    }
  };

  struct bool_expr {
    // TYPES
    struct BTrue {};

    struct BFalse {};

    struct BAnd {
      std::shared_ptr<bool_expr> a0;
      std::shared_ptr<bool_expr> a1;
    };

    struct BOr {
      std::shared_ptr<bool_expr> a0;
      std::shared_ptr<bool_expr> a1;
    };

    struct BNot {
      std::shared_ptr<bool_expr> a0;
    };

    using variant_t = std::variant<BTrue, BFalse, BAnd, BOr, BNot>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    bool_expr() {}

    explicit bool_expr(BTrue _v) : v_(_v) {}

    explicit bool_expr(BFalse _v) : v_(_v) {}

    explicit bool_expr(BAnd _v) : v_(std::move(_v)) {}

    explicit bool_expr(BOr _v) : v_(std::move(_v)) {}

    explicit bool_expr(BNot _v) : v_(std::move(_v)) {}

    static bool_expr btrue() { return bool_expr(BTrue{}); }

    static bool_expr bfalse() { return bool_expr(BFalse{}); }

    static bool_expr band(crane::shared_child_slot<bool_expr> a0,
                          crane::shared_child_slot<bool_expr> a1) {
      return bool_expr(BAnd{a0.take(), a1.take()});
    }

    static bool_expr bor(crane::shared_child_slot<bool_expr> a0,
                         crane::shared_child_slot<bool_expr> a1) {
      return bool_expr(BOr{a0.take(), a1.take()});
    }

    static bool_expr bnot(crane::shared_child_slot<bool_expr> a0) {
      return bool_expr(BNot{a0.take()});
    }

    // MANIPULATORS
    ~bool_expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<BTrue>(v_mut())) {
        return;
      }
      if (std::holds_alternative<BFalse>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<BAnd>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<BOr>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (auto *_alt = std::get_if<BNot>(&v_mut())) {
        if (!(_alt->a0 && _alt->a0.use_count() == 1)) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<bool_expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<BAnd>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<BOr>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<BNot>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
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

    bool_expr(const bool_expr &) = default;
    bool_expr &operator=(const bool_expr &) = default;
    bool_expr(bool_expr &&) = default;
    bool_expr &operator=(bool_expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    bool_expr simplify_bool() const {
      const bool_expr *_self = this;

      // Explicit stack for the non-tail recursion of simplify_bool.
      struct _call {
        const bool_expr *_self;
      };

      struct _after_first_simplify_bool {
        const bool_expr *b;
      };

      struct _after_second_simplify_bool {};

      struct _after_second_simplify_bool_in_BAnd {
        bool_expr a_;
      };

      struct _after_second_simplify_bool_in_BOr {
        bool_expr a_;
      };

      struct _after_second_simplify_bool_in_BNot {
        bool_expr a_;
      };

      struct _after_first_simplify_bool_in_BOr {
        const bool_expr *b;
      };

      struct _after_second_simplify_bool_in_BFalse {};

      struct _after_second_simplify_bool_in_BAnd_2 {
        bool_expr a_;
      };

      struct _after_second_simplify_bool_in_BOr_2 {
        bool_expr a_;
      };

      struct _after_second_simplify_bool_in_BNot_2 {
        bool_expr a_;
      };

      struct _after_simplify_bool {};

      using _frame = std::variant<
          _call, _after_first_simplify_bool, _after_second_simplify_bool,
          _after_second_simplify_bool_in_BAnd,
          _after_second_simplify_bool_in_BOr,
          _after_second_simplify_bool_in_BNot,
          _after_first_simplify_bool_in_BOr,
          _after_second_simplify_bool_in_BFalse,
          _after_second_simplify_bool_in_BAnd_2,
          _after_second_simplify_bool_in_BOr_2,
          _after_second_simplify_bool_in_BNot_2, _after_simplify_bool>;
      bool_expr _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<bool_expr::BTrue>(_sv.v())) {
            _result = bool_expr::btrue();
          } else if (std::holds_alternative<bool_expr::BFalse>(_sv.v())) {
            _result = bool_expr::bfalse();
          } else if (std::holds_alternative<bool_expr::BAnd>(_sv.v())) {
            const auto &[a, b] = std::get<bool_expr::BAnd>(_sv.v());
            _stack.emplace_back(_after_first_simplify_bool{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else if (std::holds_alternative<bool_expr::BOr>(_sv.v())) {
            const auto &[a, b] = std::get<bool_expr::BOr>(_sv.v());
            _stack.emplace_back(_after_first_simplify_bool_in_BOr{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[a] = std::get<bool_expr::BNot>(_sv.v());
            _stack.emplace_back(_after_simplify_bool{});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_simplify_bool>(_popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_simplify_bool>(_popped));
          _stack.pop_back();
          const bool_expr &b = *b_ptr;
          bool_expr _tmp5 = std::move(_result);
          if (std::holds_alternative<bool_expr::BTrue>(_tmp5.v_mut())) {
            _stack.emplace_back(_after_second_simplify_bool{});
            _stack.emplace_back(_call{b_ptr});
          } else if (std::holds_alternative<bool_expr::BFalse>(_tmp5.v_mut())) {
            _result = bool_expr::bfalse();
          } else if (std::holds_alternative<bool_expr::BAnd>(_tmp5.v_mut())) {
            auto &[b0, b1] = std::get<bool_expr::BAnd>(_tmp5.v_mut());
            _stack.emplace_back(
                _after_second_simplify_bool_in_BAnd{bool_expr::band(
                    crane::shared_child(b0), crane::shared_child(b1))});
            _stack.emplace_back(_call{b_ptr});
          } else if (std::holds_alternative<bool_expr::BOr>(_tmp5.v_mut())) {
            auto &[b0, b1] = std::get<bool_expr::BOr>(_tmp5.v_mut());
            _stack.emplace_back(
                _after_second_simplify_bool_in_BOr{bool_expr::bor(
                    crane::shared_child(b0), crane::shared_child(b1))});
            _stack.emplace_back(_call{b_ptr});
          } else {
            auto &[b0] = std::get<bool_expr::BNot>(_tmp5.v_mut());
            _stack.emplace_back(_after_second_simplify_bool_in_BNot{
                bool_expr::bnot(crane::shared_child(b0))});
            _stack.emplace_back(_call{b_ptr});
          }
        } else if (std::holds_alternative<_after_second_simplify_bool>(_popped)) {
          _stack.pop_back();
          bool_expr _tmp1 = std::move(_result);
          if (std::holds_alternative<bool_expr::BTrue>(_tmp1.v_mut())) {
            _result = bool_expr::btrue();
          } else if (std::holds_alternative<bool_expr::BFalse>(_tmp1.v_mut())) {
            _result = bool_expr::bfalse();
          } else if (std::holds_alternative<bool_expr::BAnd>(_tmp1.v_mut())) {
            auto &[b0, b1] = std::get<bool_expr::BAnd>(_tmp1.v_mut());
            _result = bool_expr::band(crane::shared_child(b0),
                                      crane::shared_child(b1));
          } else if (std::holds_alternative<bool_expr::BOr>(_tmp1.v_mut())) {
            auto &[b0, b1] = std::get<bool_expr::BOr>(_tmp1.v_mut());
            _result = bool_expr::bor(crane::shared_child(b0),
                                     crane::shared_child(b1));
          } else {
            auto &[b0] = std::get<bool_expr::BNot>(_tmp1.v_mut());
            _result = bool_expr::bnot(crane::shared_child(b0));
          }
        } else if (std::holds_alternative<_after_second_simplify_bool_in_BAnd>(
                       _popped)) {
          auto [a_] =
              std::move(std::get<_after_second_simplify_bool_in_BAnd>(_popped));
          _stack.pop_back();
          bool_expr _tmp2 = std::move(_result);
          if (std::holds_alternative<bool_expr::BTrue>(_tmp2.v_mut())) {
            _result = std::move(a_);
          } else if (std::holds_alternative<bool_expr::BFalse>(_tmp2.v_mut())) {
            _result = bool_expr::bfalse();
          } else if (std::holds_alternative<bool_expr::BAnd>(_tmp2.v_mut())) {
            auto &[b2, b3] = std::get<bool_expr::BAnd>(_tmp2.v_mut());
            _result = bool_expr::band(std::move(a_),
                                      bool_expr::band(crane::shared_child(b2),
                                                      crane::shared_child(b3)));
          } else if (std::holds_alternative<bool_expr::BOr>(_tmp2.v_mut())) {
            auto &[b2, b3] = std::get<bool_expr::BOr>(_tmp2.v_mut());
            _result = bool_expr::band(std::move(a_),
                                      bool_expr::bor(crane::shared_child(b2),
                                                     crane::shared_child(b3)));
          } else {
            auto &[b2] = std::get<bool_expr::BNot>(_tmp2.v_mut());
            _result = bool_expr::band(std::move(a_),
                                      bool_expr::bnot(crane::shared_child(b2)));
          }
        } else if (std::holds_alternative<_after_second_simplify_bool_in_BOr>(
                       _popped)) {
          auto [a_] =
              std::move(std::get<_after_second_simplify_bool_in_BOr>(_popped));
          _stack.pop_back();
          bool_expr _tmp3 = std::move(_result);
          if (std::holds_alternative<bool_expr::BTrue>(_tmp3.v_mut())) {
            _result = std::move(a_);
          } else if (std::holds_alternative<bool_expr::BFalse>(_tmp3.v_mut())) {
            _result = bool_expr::bfalse();
          } else if (std::holds_alternative<bool_expr::BAnd>(_tmp3.v_mut())) {
            auto &[b2, b3] = std::get<bool_expr::BAnd>(_tmp3.v_mut());
            _result = bool_expr::band(std::move(a_),
                                      bool_expr::band(crane::shared_child(b2),
                                                      crane::shared_child(b3)));
          } else if (std::holds_alternative<bool_expr::BOr>(_tmp3.v_mut())) {
            auto &[b2, b3] = std::get<bool_expr::BOr>(_tmp3.v_mut());
            _result = bool_expr::band(std::move(a_),
                                      bool_expr::bor(crane::shared_child(b2),
                                                     crane::shared_child(b3)));
          } else {
            auto &[b2] = std::get<bool_expr::BNot>(_tmp3.v_mut());
            _result = bool_expr::band(std::move(a_),
                                      bool_expr::bnot(crane::shared_child(b2)));
          }
        } else if (std::holds_alternative<_after_second_simplify_bool_in_BNot>(
                       _popped)) {
          auto [a_] =
              std::move(std::get<_after_second_simplify_bool_in_BNot>(_popped));
          _stack.pop_back();
          bool_expr _tmp4 = std::move(_result);
          if (std::holds_alternative<bool_expr::BTrue>(_tmp4.v_mut())) {
            _result = std::move(a_);
          } else if (std::holds_alternative<bool_expr::BFalse>(_tmp4.v_mut())) {
            _result = bool_expr::bfalse();
          } else if (std::holds_alternative<bool_expr::BAnd>(_tmp4.v_mut())) {
            auto &[b1, b2] = std::get<bool_expr::BAnd>(_tmp4.v_mut());
            _result = bool_expr::band(std::move(a_),
                                      bool_expr::band(crane::shared_child(b1),
                                                      crane::shared_child(b2)));
          } else if (std::holds_alternative<bool_expr::BOr>(_tmp4.v_mut())) {
            auto &[b1, b2] = std::get<bool_expr::BOr>(_tmp4.v_mut());
            _result = bool_expr::band(std::move(a_),
                                      bool_expr::bor(crane::shared_child(b1),
                                                     crane::shared_child(b2)));
          } else {
            auto &[b1] = std::get<bool_expr::BNot>(_tmp4.v_mut());
            _result = bool_expr::band(std::move(a_),
                                      bool_expr::bnot(crane::shared_child(b1)));
          }
        } else if (std::holds_alternative<_after_first_simplify_bool_in_BOr>(
                       _popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_simplify_bool_in_BOr>(_popped));
          _stack.pop_back();
          const bool_expr &b = *b_ptr;
          bool_expr _tmp10 = std::move(_result);
          if (std::holds_alternative<bool_expr::BTrue>(_tmp10.v_mut())) {
            _result = bool_expr::btrue();
          } else if (std::holds_alternative<bool_expr::BFalse>(_tmp10.v_mut())) {
            _stack.emplace_back(_after_second_simplify_bool_in_BFalse{});
            _stack.emplace_back(_call{b_ptr});
          } else if (std::holds_alternative<bool_expr::BAnd>(_tmp10.v_mut())) {
            auto &[b0, b1] = std::get<bool_expr::BAnd>(_tmp10.v_mut());
            _stack.emplace_back(
                _after_second_simplify_bool_in_BAnd_2{bool_expr::band(
                    crane::shared_child(b0), crane::shared_child(b1))});
            _stack.emplace_back(_call{b_ptr});
          } else if (std::holds_alternative<bool_expr::BOr>(_tmp10.v_mut())) {
            auto &[b0, b1] = std::get<bool_expr::BOr>(_tmp10.v_mut());
            _stack.emplace_back(
                _after_second_simplify_bool_in_BOr_2{bool_expr::bor(
                    crane::shared_child(b0), crane::shared_child(b1))});
            _stack.emplace_back(_call{b_ptr});
          } else {
            auto &[b0] = std::get<bool_expr::BNot>(_tmp10.v_mut());
            _stack.emplace_back(_after_second_simplify_bool_in_BNot_2{
                bool_expr::bnot(crane::shared_child(b0))});
            _stack.emplace_back(_call{b_ptr});
          }
        } else if (
                std::holds_alternative<_after_second_simplify_bool_in_BFalse>(
                    _popped)) {
          _stack.pop_back();
          bool_expr _tmp6 = std::move(_result);
          if (std::holds_alternative<bool_expr::BTrue>(_tmp6.v_mut())) {
            _result = bool_expr::btrue();
          } else if (std::holds_alternative<bool_expr::BFalse>(_tmp6.v_mut())) {
            _result = bool_expr::bfalse();
          } else if (std::holds_alternative<bool_expr::BAnd>(_tmp6.v_mut())) {
            auto &[b0, b1] = std::get<bool_expr::BAnd>(_tmp6.v_mut());
            _result = bool_expr::band(crane::shared_child(b0),
                                      crane::shared_child(b1));
          } else if (std::holds_alternative<bool_expr::BOr>(_tmp6.v_mut())) {
            auto &[b0, b1] = std::get<bool_expr::BOr>(_tmp6.v_mut());
            _result = bool_expr::bor(crane::shared_child(b0),
                                     crane::shared_child(b1));
          } else {
            auto &[b0] = std::get<bool_expr::BNot>(_tmp6.v_mut());
            _result = bool_expr::bnot(crane::shared_child(b0));
          }
        } else if (
                std::holds_alternative<_after_second_simplify_bool_in_BAnd_2>(
                    _popped)) {
          auto [a_] = std::move(
              std::get<_after_second_simplify_bool_in_BAnd_2>(_popped));
          _stack.pop_back();
          bool_expr _tmp7 = std::move(_result);
          if (std::holds_alternative<bool_expr::BTrue>(_tmp7.v_mut())) {
            _result = bool_expr::btrue();
          } else if (std::holds_alternative<bool_expr::BFalse>(_tmp7.v_mut())) {
            _result = std::move(a_);
          } else if (std::holds_alternative<bool_expr::BAnd>(_tmp7.v_mut())) {
            auto &[b2, b3] = std::get<bool_expr::BAnd>(_tmp7.v_mut());
            _result = bool_expr::bor(std::move(a_),
                                     bool_expr::band(crane::shared_child(b2),
                                                     crane::shared_child(b3)));
          } else if (std::holds_alternative<bool_expr::BOr>(_tmp7.v_mut())) {
            auto &[b2, b3] = std::get<bool_expr::BOr>(_tmp7.v_mut());
            _result = bool_expr::bor(std::move(a_),
                                     bool_expr::bor(crane::shared_child(b2),
                                                    crane::shared_child(b3)));
          } else {
            auto &[b2] = std::get<bool_expr::BNot>(_tmp7.v_mut());
            _result = bool_expr::bor(std::move(a_),
                                     bool_expr::bnot(crane::shared_child(b2)));
          }
        } else if (std::holds_alternative<_after_second_simplify_bool_in_BOr_2>(
                       _popped)) {
          auto [a_] = std::move(
              std::get<_after_second_simplify_bool_in_BOr_2>(_popped));
          _stack.pop_back();
          bool_expr _tmp8 = std::move(_result);
          if (std::holds_alternative<bool_expr::BTrue>(_tmp8.v_mut())) {
            _result = bool_expr::btrue();
          } else if (std::holds_alternative<bool_expr::BFalse>(_tmp8.v_mut())) {
            _result = std::move(a_);
          } else if (std::holds_alternative<bool_expr::BAnd>(_tmp8.v_mut())) {
            auto &[b2, b3] = std::get<bool_expr::BAnd>(_tmp8.v_mut());
            _result = bool_expr::bor(std::move(a_),
                                     bool_expr::band(crane::shared_child(b2),
                                                     crane::shared_child(b3)));
          } else if (std::holds_alternative<bool_expr::BOr>(_tmp8.v_mut())) {
            auto &[b2, b3] = std::get<bool_expr::BOr>(_tmp8.v_mut());
            _result = bool_expr::bor(std::move(a_),
                                     bool_expr::bor(crane::shared_child(b2),
                                                    crane::shared_child(b3)));
          } else {
            auto &[b2] = std::get<bool_expr::BNot>(_tmp8.v_mut());
            _result = bool_expr::bor(std::move(a_),
                                     bool_expr::bnot(crane::shared_child(b2)));
          }
        } else if (
                std::holds_alternative<_after_second_simplify_bool_in_BNot_2>(
                    _popped)) {
          auto [a_] = std::move(
              std::get<_after_second_simplify_bool_in_BNot_2>(_popped));
          _stack.pop_back();
          bool_expr _tmp9 = std::move(_result);
          if (std::holds_alternative<bool_expr::BTrue>(_tmp9.v_mut())) {
            _result = bool_expr::btrue();
          } else if (std::holds_alternative<bool_expr::BFalse>(_tmp9.v_mut())) {
            _result = std::move(a_);
          } else if (std::holds_alternative<bool_expr::BAnd>(_tmp9.v_mut())) {
            auto &[b1, b2] = std::get<bool_expr::BAnd>(_tmp9.v_mut());
            _result = bool_expr::bor(std::move(a_),
                                     bool_expr::band(crane::shared_child(b1),
                                                     crane::shared_child(b2)));
          } else if (std::holds_alternative<bool_expr::BOr>(_tmp9.v_mut())) {
            auto &[b1, b2] = std::get<bool_expr::BOr>(_tmp9.v_mut());
            _result = bool_expr::bor(std::move(a_),
                                     bool_expr::bor(crane::shared_child(b1),
                                                    crane::shared_child(b2)));
          } else {
            auto &[b1] = std::get<bool_expr::BNot>(_tmp9.v_mut());
            _result = bool_expr::bor(std::move(a_),
                                     bool_expr::bnot(crane::shared_child(b1)));
          }
        } else {
          _stack.pop_back();
          bool_expr _tmp11 = std::move(_result);
          if (std::holds_alternative<bool_expr::BTrue>(_tmp11.v_mut())) {
            _result = bool_expr::bfalse();
          } else if (std::holds_alternative<bool_expr::BFalse>(_tmp11.v_mut())) {
            _result = bool_expr::btrue();
          } else if (std::holds_alternative<bool_expr::BAnd>(_tmp11.v_mut())) {
            auto &[b, b0] = std::get<bool_expr::BAnd>(_tmp11.v_mut());
            _result = bool_expr::bnot(bool_expr::band(crane::shared_child(b),
                                                      crane::shared_child(b0)));
          } else if (std::holds_alternative<bool_expr::BOr>(_tmp11.v_mut())) {
            auto &[b, b0] = std::get<bool_expr::BOr>(_tmp11.v_mut());
            _result =
                bool_expr::bnot(bool_expr::bor(crane::shared_child(b),
                                               crane::shared_child(b0)));
          } else {
            auto &[b] = std::get<bool_expr::BNot>(_tmp11.v_mut());
            _result = bool_expr::bnot(bool_expr::bnot(crane::shared_child(b)));
          }
        }
      }
      return _result;
    }

    bool eval_bool() const {
      const bool_expr *_self = this;

      // Explicit stack for the non-tail recursion of eval_bool.
      struct _call {
        const bool_expr *_self;
      };

      struct _after_first_eval_bool {
        const bool_expr *b;
      };

      struct _after_second_eval_bool {
        bool eval_bool_result;
      };

      struct _after_first_eval_bool_in_BOr {
        const bool_expr *b;
      };

      struct _after_second_eval_bool_in_BOr {
        bool eval_bool_result;
      };

      struct _after_eval_bool {};

      using _frame =
          std::variant<_call, _after_first_eval_bool, _after_second_eval_bool,
                       _after_first_eval_bool_in_BOr,
                       _after_second_eval_bool_in_BOr, _after_eval_bool>;
      bool _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<bool_expr::BTrue>(_sv.v())) {
            _result = true;
          } else if (std::holds_alternative<bool_expr::BFalse>(_sv.v())) {
            _result = false;
          } else if (std::holds_alternative<bool_expr::BAnd>(_sv.v())) {
            const auto &[a, b] = std::get<bool_expr::BAnd>(_sv.v());
            _stack.emplace_back(_after_first_eval_bool{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else if (std::holds_alternative<bool_expr::BOr>(_sv.v())) {
            const auto &[a, b] = std::get<bool_expr::BOr>(_sv.v());
            _stack.emplace_back(_after_first_eval_bool_in_BOr{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[a] = std::get<bool_expr::BNot>(_sv.v());
            _stack.emplace_back(_after_eval_bool{});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_eval_bool>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_eval_bool>(_popped));
          _stack.pop_back();
          const bool_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval_bool{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_eval_bool>(_popped)) {
          auto [eval_bool_result] =
              std::move(std::get<_after_second_eval_bool>(_popped));
          _stack.pop_back();
          _result = eval_bool_result && _result;
        } else if (std::holds_alternative<_after_first_eval_bool_in_BOr>(
                       _popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_eval_bool_in_BOr>(_popped));
          _stack.pop_back();
          const bool_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval_bool_in_BOr{_result});
          _stack.emplace_back(_call{b_ptr});
        } else if (std::holds_alternative<_after_second_eval_bool_in_BOr>(
                       _popped)) {
          auto [eval_bool_result] =
              std::move(std::get<_after_second_eval_bool_in_BOr>(_popped));
          _stack.pop_back();
          _result = eval_bool_result || _result;
        } else {
          _stack.pop_back();
          _result = !_result;
        }
      }
      return _result;
    }

    template <typename P, typename F2, typename F3, typename F4>
    P bool_expr_rec(P f, P f0, F2 &&f1, F3 &&f2, F4 &&f3) const {
      return this->template bool_expr_rect<P>(std::move(f), std::move(f0), f1,
                                              f2, f3);
    }

    template <typename P, typename F2, typename F3, typename F4>
    P bool_expr_rect(P f, P f0, F2 &&f1, F3 &&f2, F4 &&f3) const {
      const bool_expr *_self = this;

      // Explicit stack for the non-tail recursion of bool_expr_rect.
      struct _call {
        const bool_expr *_self;
      };

      struct _after_first_bool_expr_rect {
        std::shared_ptr<bool_expr> b0;
        const bool_expr *b1;
      };

      struct _after_second_bool_expr_rect {
        std::shared_ptr<bool_expr> b0;
        const bool_expr *b1;
        P bool_expr_rect_result;
      };

      struct _after_first_bool_expr_rect_in_BOr {
        std::shared_ptr<bool_expr> b0;
        const bool_expr *b1;
      };

      struct _after_second_bool_expr_rect_in_BOr {
        std::shared_ptr<bool_expr> b0;
        const bool_expr *b1;
        P bool_expr_rect_result;
      };

      struct _after_bool_expr_rect {
        std::shared_ptr<bool_expr> b0;
      };

      using _frame = std::variant<
          _call, _after_first_bool_expr_rect, _after_second_bool_expr_rect,
          _after_first_bool_expr_rect_in_BOr,
          _after_second_bool_expr_rect_in_BOr, _after_bool_expr_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<bool_expr::BTrue>(_sv.v())) {
            _result = f;
          } else if (std::holds_alternative<bool_expr::BFalse>(_sv.v())) {
            _result = f0;
          } else if (std::holds_alternative<bool_expr::BAnd>(_sv.v())) {
            const auto &[b0, b1] = std::get<bool_expr::BAnd>(_sv.v());
            _stack.emplace_back(_after_first_bool_expr_rect{b0, b1.get()});
            _stack.emplace_back(_call{b0.get()});
          } else if (std::holds_alternative<bool_expr::BOr>(_sv.v())) {
            const auto &[b0, b1] = std::get<bool_expr::BOr>(_sv.v());
            _stack.emplace_back(
                _after_first_bool_expr_rect_in_BOr{b0, b1.get()});
            _stack.emplace_back(_call{b0.get()});
          } else {
            const auto &[b0] = std::get<bool_expr::BNot>(_sv.v());
            _stack.emplace_back(_after_bool_expr_rect{b0});
            _stack.emplace_back(_call{b0.get()});
          }
        } else if (std::holds_alternative<_after_first_bool_expr_rect>(_popped)) {
          auto [b0, b1_ptr] =
              std::move(std::get<_after_first_bool_expr_rect>(_popped));
          _stack.pop_back();
          const bool_expr &b1 = *b1_ptr;
          _stack.emplace_back(_after_second_bool_expr_rect{std::move(b0), &b1,
                                                           std::move(_result)});
          _stack.emplace_back(_call{b1_ptr});
        } else if (
                std::holds_alternative<_after_second_bool_expr_rect>(_popped)) {
          auto [b0, b1_ptr, bool_expr_rect_result] =
              std::move(std::get<_after_second_bool_expr_rect>(_popped));
          _stack.pop_back();
          const bool_expr &b1 = *b1_ptr;
          _result =
              f1(*b0, std::move(bool_expr_rect_result), b1, std::move(_result));
        } else if (std::holds_alternative<_after_first_bool_expr_rect_in_BOr>(
                       _popped)) {
          auto [b0, b1_ptr] =
              std::move(std::get<_after_first_bool_expr_rect_in_BOr>(_popped));
          _stack.pop_back();
          const bool_expr &b1 = *b1_ptr;
          _stack.emplace_back(_after_second_bool_expr_rect_in_BOr{
              std::move(b0), &b1, std::move(_result)});
          _stack.emplace_back(_call{b1_ptr});
        } else if (std::holds_alternative<_after_second_bool_expr_rect_in_BOr>(
                       _popped)) {
          auto [b0, b1_ptr, bool_expr_rect_result] =
              std::move(std::get<_after_second_bool_expr_rect_in_BOr>(_popped));
          _stack.pop_back();
          const bool_expr &b1 = *b1_ptr;
          _result =
              f2(*b0, std::move(bool_expr_rect_result), b1, std::move(_result));
        } else {
          auto [b0] = std::move(std::get<_after_bool_expr_rect>(_popped));
          _stack.pop_back();
          _result = f3(*b0, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct list_expr {
    // TYPES
    struct LNil {};

    struct LCons {
      uint64_t a0;
      std::shared_ptr<list_expr> a1;
    };

    struct LAppend {
      std::shared_ptr<list_expr> a0;
      std::shared_ptr<list_expr> a1;
    };

    struct LReplicate {
      uint64_t a0;
      uint64_t a1;
    };

    using variant_t = std::variant<LNil, LCons, LAppend, LReplicate>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    list_expr() {}

    explicit list_expr(LNil _v) : v_(_v) {}

    explicit list_expr(LCons _v) : v_(std::move(_v)) {}

    explicit list_expr(LAppend _v) : v_(std::move(_v)) {}

    explicit list_expr(LReplicate _v) : v_(std::move(_v)) {}

    static list_expr lnil() { return list_expr(LNil{}); }

    static list_expr lcons(uint64_t a0,
                           crane::shared_child_slot<list_expr> a1) {
      return list_expr(LCons{a0, a1.take()});
    }

    static list_expr lappend(crane::shared_child_slot<list_expr> a0,
                             crane::shared_child_slot<list_expr> a1) {
      return list_expr(LAppend{a0.take(), a1.take()});
    }

    static list_expr lreplicate(uint64_t a0, uint64_t a1) {
      return list_expr(LReplicate{a0, a1});
    }

    // MANIPULATORS
    ~list_expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<LNil>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<LCons>(&v_mut())) {
        if (!(_alt->a1 && _alt->a1.use_count() == 1)) {
          return;
        }
      }
      if (auto *_alt = std::get_if<LAppend>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      if (std::holds_alternative<LReplicate>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<list_expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<LCons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
        if (auto *_alt = std::get_if<LAppend>(&_v)) {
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

    list_expr(const list_expr &) = default;
    list_expr &operator=(const list_expr &) = default;
    list_expr(list_expr &&) = default;
    list_expr &operator=(list_expr &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t list_expr_size() const {
      const list_expr *_self = this;

      // Explicit stack for the non-tail recursion of list_expr_size.
      struct _call {
        const list_expr *_self;
      };

      struct _after_list_expr_size {};

      struct _after_first_list_expr_size {
        const list_expr *b;
      };

      struct _after_second_list_expr_size {
        uint64_t list_expr_size_result;
      };

      using _frame = std::variant<_call, _after_list_expr_size,
                                  _after_first_list_expr_size,
                                  _after_second_list_expr_size>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<list_expr::LCons>(_sv.v())) {
            const auto &[_, rest] = std::get<list_expr::LCons>(_sv.v());
            _stack.emplace_back(_after_list_expr_size{});
            _stack.emplace_back(_call{rest.get()});
          } else if (std::holds_alternative<list_expr::LAppend>(_sv.v())) {
            const auto &[a, b] = std::get<list_expr::LAppend>(_sv.v());
            _stack.emplace_back(_after_first_list_expr_size{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            _result = 1;
          }
        } else if (std::holds_alternative<_after_list_expr_size>(_popped)) {
          _stack.pop_back();
          ++_result;
        } else if (std::holds_alternative<_after_first_list_expr_size>(_popped)) {
          auto [b_ptr] =
              std::move(std::get<_after_first_list_expr_size>(_popped));
          _stack.pop_back();
          const list_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_list_expr_size{_result});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [list_expr_size_result] =
              std::move(std::get<_after_second_list_expr_size>(_popped));
          _stack.pop_back();
          _result = UINT64_C(1) + list_expr_size_result + _result;
        }
      }
      return _result;
    }

    List<uint64_t> eval_list() const {
      const list_expr *_self = this;

      // Explicit stack for the non-tail recursion of eval_list.
      struct _call {
        const list_expr *_self;
      };

      struct _after_eval_list {
        uint64_t x;
      };

      struct _after_first_eval_list {
        const list_expr *b;
      };

      struct _after_second_eval_list {
        List<uint64_t> eval_list_result;
      };

      using _frame =
          std::variant<_call, _after_eval_list, _after_first_eval_list,
                       _after_second_eval_list>;
      List<uint64_t> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<list_expr::LNil>(_sv.v())) {
            _result = List<uint64_t>::nil();
          } else if (std::holds_alternative<list_expr::LCons>(_sv.v())) {
            const auto &[x, rest] = std::get<list_expr::LCons>(_sv.v());
            _stack.emplace_back(_after_eval_list{x});
            _stack.emplace_back(_call{rest.get()});
          } else if (std::holds_alternative<list_expr::LAppend>(_sv.v())) {
            const auto &[a, b] = std::get<list_expr::LAppend>(_sv.v());
            _stack.emplace_back(_after_first_eval_list{b.get()});
            _stack.emplace_back(_call{a.get()});
          } else {
            const auto &[n, x] = std::get<list_expr::LReplicate>(_sv.v());
            _result = ListDef::repeat<uint64_t>(x, n);
          }
        } else if (std::holds_alternative<_after_eval_list>(_popped)) {
          auto [x] = std::move(std::get<_after_eval_list>(_popped));
          _stack.pop_back();
          _result = List<uint64_t>::cons(x, std::move(_result));
        } else if (std::holds_alternative<_after_first_eval_list>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_eval_list>(_popped));
          _stack.pop_back();
          const list_expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval_list{std::move(_result)});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [eval_list_result] =
              std::move(std::get<_after_second_eval_list>(_popped));
          _stack.pop_back();
          _result = eval_list_result.app(std::move(_result));
        }
      }
      return _result;
    }

    template <typename P, typename F1, typename F2, typename F3>
    P list_expr_rec(P f, F1 &&f0, F2 &&f1, F3 &&f2) const {
      return this->template list_expr_rect<P>(std::move(f), f0, f1, f2);
    }

    template <typename P, typename F1, typename F2, typename F3>
      requires std::is_invocable_r_v<P, F3 &, const uint64_t &,
                                     const uint64_t &>
    P list_expr_rect(P f, F1 &&f0, F2 &&f1, F3 &&f2) const {
      const list_expr *_self = this;

      // Explicit stack for the non-tail recursion of list_expr_rect.
      struct _call {
        const list_expr *_self;
      };

      struct _after_list_expr_rect {
        uint64_t n;
        std::shared_ptr<list_expr> l0;
      };

      struct _after_first_list_expr_rect {
        std::shared_ptr<list_expr> l0;
        const list_expr *l1;
      };

      struct _after_second_list_expr_rect {
        std::shared_ptr<list_expr> l0;
        const list_expr *l1;
        P list_expr_rect_result;
      };

      using _frame = std::variant<_call, _after_list_expr_rect,
                                  _after_first_list_expr_rect,
                                  _after_second_list_expr_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<list_expr::LNil>(_sv.v())) {
            _result = f;
          } else if (std::holds_alternative<list_expr::LCons>(_sv.v())) {
            const auto &[n, l0] = std::get<list_expr::LCons>(_sv.v());
            _stack.emplace_back(_after_list_expr_rect{n, l0});
            _stack.emplace_back(_call{l0.get()});
          } else if (std::holds_alternative<list_expr::LAppend>(_sv.v())) {
            const auto &[l0, l1] = std::get<list_expr::LAppend>(_sv.v());
            _stack.emplace_back(_after_first_list_expr_rect{l0, l1.get()});
            _stack.emplace_back(_call{l0.get()});
          } else {
            const auto &[n, n0] = std::get<list_expr::LReplicate>(_sv.v());
            _result = f2(n, n0);
          }
        } else if (std::holds_alternative<_after_list_expr_rect>(_popped)) {
          auto [n, l0] = std::move(std::get<_after_list_expr_rect>(_popped));
          _stack.pop_back();
          _result = f0(n, *l0, std::move(_result));
        } else if (std::holds_alternative<_after_first_list_expr_rect>(_popped)) {
          auto [l0, l1_ptr] =
              std::move(std::get<_after_first_list_expr_rect>(_popped));
          _stack.pop_back();
          const list_expr &l1 = *l1_ptr;
          _stack.emplace_back(_after_second_list_expr_rect{std::move(l0), &l1,
                                                           std::move(_result)});
          _stack.emplace_back(_call{l1_ptr});
        } else {
          auto [l0, l1_ptr, list_expr_rect_result] =
              std::move(std::get<_after_second_list_expr_rect>(_popped));
          _stack.pop_back();
          const list_expr &l1 = *l1_ptr;
          _result =
              f1(*l0, std::move(list_expr_rect_result), l1, std::move(_result));
        }
      }
      return _result;
    }
  };
};

template <typename A> List<A> ListDef::repeat(const A &x, uint64_t n) {
  // Builds the result front to back: _write points at the empty tail the next
  // cell fills.
  std::optional<List<A>> _root{};
  std::shared_ptr<List<A>> *_write = nullptr;
  while (n != 0) {
    auto _cell = typename List<A>::Cons(x, nullptr);
    List<A> &_node =
        _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
               : _root.emplace(std::move(_cell));
    _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
    --n;
    continue;
  }
  auto _value = List<A>::nil();
  (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
          : _root.emplace(std::move(_value)));
  return std::move(*_root);
}
