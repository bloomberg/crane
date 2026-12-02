#pragma once
/// @file

#include <atomic>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>
#define CRANE_ARENA 1
#include "arena.h"
#include "crane_fn.h"
#include "small_vector.h"

/// bool_ is the datatype of the boolean values `true` and `false`
enum class Bool_ { TRUE_, FALSE_ };

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O. Numbers in nat can be
/// denoted using a decimal notation; e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(Nat a0) {
    return Nat(S{crane::arena_make_shared<Nat>(std::move(a0))});
  }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[p] = std::get<Nat::S>(_sv.v());
        auto _cell = Nat::S(nullptr);
        Nat &_node =
            _write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Nat::S>(_node.v_mut()).a0;
        cur = p.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct PeanoNat {
  static Bool_ leb(const Nat &n, const Nat &m);
  static Bool_ ltb(const Nat &n, const Nat &m);
  static Nat max(const Nat &n, const Nat &m);
};

struct Comp {
  struct expr {
    // TYPES
    struct Lit {
      Nat a0;
    };

    struct Add {
      std::shared_ptr<expr> a0;
      std::shared_ptr<expr> a1;
    };

    using variant_t = std::variant<Lit, Add>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Lit _v) : v_(std::move(_v)) {}

    explicit expr(Add _v) : v_(std::move(_v)) {}

    static expr lit(Nat a0) { return expr(Lit{std::move(a0)}); }

    static expr add(expr a0, expr a1) {
      return expr(Add{crane::arena_make_shared<expr>(std::move(a0)),
                      crane::arena_make_shared<expr>(std::move(a1))});
    }

    // MANIPULATORS
    ~expr() {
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
      crane::small_vector<std::shared_ptr<expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Add>(&_v)) {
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

    Nat esize() const {
      const expr *_self = this;

      // Explicit stack for the non-tail recursion of esize.
      struct _call {
        const expr *_self;
      };

      struct _after_first_esize {
        const expr *b;
      };

      struct _after_second_esize {
        Nat esize_result;
      };

      using _frame =
          std::variant<_call, _after_first_esize, _after_second_esize>;
      Nat _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<expr::Lit>(_sv.v())) {
            _result = Nat::s(Nat::o());
          } else {
            const auto &[a, b] = std::get<expr::Add>(_sv.v());
            _stack.emplace_back(_after_first_esize{b.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_esize>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_esize>(_popped));
          _stack.pop_back();
          const expr &b = *b_ptr;
          _stack.emplace_back(_after_second_esize{std::move(_result)});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [esize_result] =
              std::move(std::get<_after_second_esize>(_popped));
          _stack.pop_back();
          _result =
              Nat::s(Nat::o()).add(std::move(esize_result)).add(
                  std::move(_result));
        }
      }
      return _result;
    }

    Nat eval() const {
      const expr *_self = this;

      // Explicit stack for the non-tail recursion of eval.
      struct _call {
        const expr *_self;
      };

      struct _after_first_eval {
        const expr *b;
      };

      struct _after_second_eval {
        Nat eval_result;
      };

      using _frame = std::variant<_call, _after_first_eval, _after_second_eval>;
      Nat _result{};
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
          } else {
            const auto &[a, b] = std::get<expr::Add>(_sv.v());
            _stack.emplace_back(_after_first_eval{b.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_eval>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_eval>(_popped));
          _stack.pop_back();
          const expr &b = *b_ptr;
          _stack.emplace_back(_after_second_eval{std::move(_result)});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [eval_result] = std::move(std::get<_after_second_eval>(_popped));
          _stack.pop_back();
          _result = eval_result.add(std::move(_result));
        }
      }
      return _result;
    }

    template <typename P, typename F0, typename F1>
    P expr_rec(F0 &&f, F1 &&f0) const {
      return this->template expr_rect<P>(f, f0);
    }

    template <typename P, typename F0, typename F1>
      requires std::is_invocable_r_v<P, F0 &, const Nat &>
    P expr_rect(F0 &&f, F1 &&f0) const {
      const expr *_self = this;

      // Explicit stack for the non-tail recursion of expr_rect.
      struct _call {
        const expr *_self;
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

      using _frame =
          std::variant<_call, _after_first_expr_rect, _after_second_expr_rect>;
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
          } else {
            const auto &[e0, e1] = std::get<expr::Add>(_sv.v());
            _stack.emplace_back(_after_first_expr_rect{e0, e1.get()});
            _stack.emplace_back(_call{e0.get()});
          }
        } else if (std::holds_alternative<_after_first_expr_rect>(_popped)) {
          auto [e0, e1_ptr] =
              std::move(std::get<_after_first_expr_rect>(_popped));
          _stack.pop_back();
          const expr &e1 = *e1_ptr;
          _stack.emplace_back(
              _after_second_expr_rect{std::move(e0), &e1, std::move(_result)});
          _stack.emplace_back(_call{e1_ptr});
        } else {
          auto [e0, e1_ptr, expr_rect_result] =
              std::move(std::get<_after_second_expr_rect>(_popped));
          _stack.pop_back();
          const expr &e1 = *e1_ptr;
          _result =
              f0(*e0, std::move(expr_rect_result), e1, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct avl {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<avl> a0;
      Nat a1;
      expr a2;
      std::shared_ptr<avl> a3;
      Nat a4;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    avl() {}

    explicit avl(Leaf _v) : v_(_v) {}

    explicit avl(Node _v) : v_(std::move(_v)) {}

    static avl leaf() { return avl(Leaf{}); }

    static avl node(avl a0, Nat a1, expr a2, avl a3, Nat a4) {
      return avl(
          Node{crane::arena_make_shared<avl>(std::move(a0)), std::move(a1),
               std::move(a2), crane::arena_make_shared<avl>(std::move(a3)),
               std::move(a4)});
    }

    // MANIPULATORS
    ~avl() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a3 && _alt->a3.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<avl>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a3 && _alt->a3.use_count() == 1) {
            _stack.push_back(std::move(_alt->a3));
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

    avl(const avl &) = default;
    avl &operator=(const avl &) = default;
    avl(avl &&) = default;
    avl &operator=(avl &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    Nat size() const {
      const avl *_self = this;

      // Explicit stack for the non-tail recursion of size.
      struct _call {
        const avl *_self;
      };

      struct _after_first_size {
        const avl *r;
      };

      struct _after_second_size {
        Nat size_result;
      };

      using _frame = std::variant<_call, _after_first_size, _after_second_size>;
      Nat _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<avl::Leaf>(_sv.v())) {
            _result = Nat::o();
          } else {
            const auto &[l, _, _, r, _] = std::get<avl::Node>(_sv.v());
            _stack.emplace_back(_after_first_size{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_size>(_popped)) {
          auto [r_ptr] = std::move(std::get<_after_first_size>(_popped));
          _stack.pop_back();
          const avl &r = *r_ptr;
          _stack.emplace_back(_after_second_size{std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [size_result] = std::move(std::get<_after_second_size>(_popped));
          _stack.pop_back();
          _result =
              Nat::s(Nat::o()).add(std::move(size_result)).add(
                  std::move(_result));
        }
      }
      return _result;
    }

    expr find(const Nat &k) const {
      // Tail recursion as a loop.
      const avl *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<avl::Leaf>(_sv.v())) {
          return expr::lit(Nat::o());
        } else {
          const auto &[l, k_, v_, r, _] = std::get<avl::Node>(_sv.v());
          switch (PeanoNat::ltb(k, k_)) {
          case Bool_::TRUE_: {
            cur = l.get();
            break;
          }
          case Bool_::FALSE_: {
            switch (PeanoNat::ltb(k_, k)) {
            case Bool_::TRUE_: {
              cur = r.get();
              break;
            }
            case Bool_::FALSE_: {
              return v_;
            }
            default:
              std::unreachable();
            }
            break;
          }
          default:
            std::unreachable();
          }
        }
      }
    }

    avl insert(const Nat &k, const expr &v) const {
      const avl *_self = this;

      // Explicit stack for the non-tail recursion of insert.
      struct _call {
        const avl *_self;
      };

      struct _after_insert {
        Nat k_;
        expr v_;
        std::shared_ptr<avl> r;
      };

      struct _after_insert_in_Node {
        std::shared_ptr<avl> l;
        Nat k_;
        expr v_;
      };

      using _frame = std::variant<_call, _after_insert, _after_insert_in_Node>;
      avl _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<avl::Leaf>(_sv.v())) {
            _result = avl::leaf().mk(k, v, avl::leaf());
          } else {
            const auto &[l, k_, v_, r, h] = std::get<avl::Node>(_sv.v());
            switch (PeanoNat::ltb(k, k_)) {
            case Bool_::TRUE_: {
              _stack.emplace_back(_after_insert{k_, v_, r});
              _stack.emplace_back(_call{l.get()});
              break;
            }
            case Bool_::FALSE_: {
              switch (PeanoNat::ltb(k_, k)) {
              case Bool_::TRUE_: {
                _stack.emplace_back(_after_insert_in_Node{l, k_, v_});
                _stack.emplace_back(_call{r.get()});
                break;
              }
              case Bool_::FALSE_: {
                _result = avl::node(crane::shared_child(l), k, v,
                                    crane::shared_child(r), h);
                break;
              }
              default:
                std::unreachable();
              }
              break;
            }
            default:
              std::unreachable();
            }
          }
        } else if (std::holds_alternative<_after_insert>(_popped)) {
          auto [k_, v_, r] = std::move(std::get<_after_insert>(_popped));
          _stack.pop_back();
          _result = _result.balance(k_, v_, *r);
        } else {
          auto [l, k_, v_] =
              std::move(std::get<_after_insert_in_Node>(_popped));
          _stack.pop_back();
          _result = l->balance(k_, v_, std::move(_result));
        }
      }
      return _result;
    }

    avl balance(const Nat &k, const expr &v, const avl &r) const {
      Nat hl = this->height();
      Nat hr = r.height();
      switch (PeanoNat::ltb(Nat::s(Nat::s(hr)), hl)) {
      case Bool_::TRUE_: {
        return this->rotate_right(k, v, r);
      }
      case Bool_::FALSE_: {
        switch (PeanoNat::ltb(Nat::s(Nat::s(std::move(hl))), hr)) {
        case Bool_::TRUE_: {
          return this->rotate_left(k, v, r);
        }
        case Bool_::FALSE_: {
          return this->mk(k, v, r);
        }
        default:
          std::unreachable();
        }
        break;
      }
      default:
        std::unreachable();
      }
    }

    avl rotate_left(const Nat &k, const expr &v, const avl &r) const {
      if (std::holds_alternative<avl::Leaf>(r.v())) {
        return this->mk(k, v, r);
      } else {
        const auto &[rl, rk, rv, rr, _] = std::get<avl::Node>(r.v());
        return this->mk(k, v, *rl).mk(rk, rv, *rr);
      }
    }

    avl rotate_right(const Nat &k, const expr &v, const avl &r) const {
      if (std::holds_alternative<avl::Leaf>(this->v())) {
        return this->mk(k, v, r);
      } else {
        const auto &[ll, lk, lv, lr, _] = std::get<avl::Node>(this->v());
        return ll->mk(lk, lv, lr->mk(k, v, r));
      }
    }

    avl mk(const Nat &k, const expr &v, const avl &r) const {
      return avl::node(
          crane::shared_child(this), k, v, r,
          Nat::s(Nat::o()).add(PeanoNat::max(this->height(), r.height())));
    }

    Nat height() const {
      if (std::holds_alternative<avl::Leaf>(this->v())) {
        return Nat::o();
      } else {
        const auto &[_, _, _, _, h] = std::get<avl::Node>(this->v());
        return h;
      }
    }

    template <typename P, typename F1> P avl_rec(P f, F1 &&f0) const {
      return this->template avl_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P avl_rect(P f, F1 &&f0) const {
      const avl *_self = this;

      // Explicit stack for the non-tail recursion of avl_rect.
      struct _call {
        const avl *_self;
      };

      struct _after_first_avl_rect {
        std::shared_ptr<avl> a0;
        Nat n;
        expr e;
        const avl *a1;
        Nat n0;
      };

      struct _after_second_avl_rect {
        std::shared_ptr<avl> a0;
        Nat n;
        expr e;
        const avl *a1;
        Nat n0;
        P avl_rect_result;
      };

      using _frame =
          std::variant<_call, _after_first_avl_rect, _after_second_avl_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<avl::Leaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[a0, n, e, a1, n0] = std::get<avl::Node>(_sv.v());
            _stack.emplace_back(_after_first_avl_rect{a0, n, e, a1.get(), n0});
            _stack.emplace_back(_call{a0.get()});
          }
        } else if (std::holds_alternative<_after_first_avl_rect>(_popped)) {
          auto [a0, n, e, a1_ptr, n0] =
              std::move(std::get<_after_first_avl_rect>(_popped));
          _stack.pop_back();
          const avl &a1 = *a1_ptr;
          _stack.emplace_back(
              _after_second_avl_rect{std::move(a0), std::move(n), std::move(e),
                                     &a1, std::move(n0), std::move(_result)});
          _stack.emplace_back(_call{a1_ptr});
        } else {
          auto [a0, n, e, a1_ptr, n0, avl_rect_result] =
              std::move(std::get<_after_second_avl_rect>(_popped));
          _stack.pop_back();
          const avl &a1 = *a1_ptr;
          _result = f0(*a0, std::move(avl_rect_result), n, e, a1,
                       std::move(_result), n0);
        }
      }
      return _result;
    }
  };
};
