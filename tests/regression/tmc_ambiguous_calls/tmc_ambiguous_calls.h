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

/// Recursive functions where one constructor holds several recursive calls.
/// Tail modulo cons can continue by only one of them, so these are lowered with
/// an explicit frame stack instead, and must not overflow the C++ stack on deep
/// inputs.
struct TmcAmbiguousCalls {
  /// The OCaml manual's example: the definition sits in a pair, the body is a
  /// direct constructor argument.
  struct exp {
    // TYPES
    struct Var {
      uint64_t v_0;
    };

    struct Let {
      std::shared_ptr<std::pair<uint64_t, exp>> b;
      std::shared_ptr<exp> body;
    };

    using variant_t = std::variant<Var, Let>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    exp() {}

    explicit exp(Var _v) : v_(std::move(_v)) {}

    explicit exp(Let _v) : v_(std::move(_v)) {}

    static exp var(uint64_t v_0) { return exp(Var{v_0}); }

    static exp let(std::pair<uint64_t, exp> b,
                   crane::shared_child_slot<exp> body) {
      return exp(Let{std::make_shared<std::pair<uint64_t, exp>>(std::move(b)),
                     body.take()});
    }

    // MANIPULATORS
    ~exp() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Var>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<exp>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Let>(&_v)) {
          if (_alt->b && _alt->b.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _stack.push_back(std::make_shared<exp>(std::move(_alt->b->second)));
            _alt->b.reset();
          }
          if (_alt->body && _alt->body.use_count() == 1) {
            _stack.push_back(std::move(_alt->body));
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

    exp(const exp &) = default;
    exp &operator=(const exp &) = default;
    exp(exp &&) = default;
    exp &operator=(exp &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename F>
      requires std::is_invocable_r_v<uint64_t, F &, const uint64_t &> &&
               std::is_invocable_r_v<uint64_t, F &, uint64_t &>
    exp map_vars(F &&f) const {
      const exp *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const exp *_self;
      };

      struct _after_first_map_vars {
        const exp *body;
        uint64_t v;
      };

      struct _after_second_map_vars {
        uint64_t v;
        exp map_vars_result;
      };

      using _frame =
          std::variant<_call, _after_first_map_vars, _after_second_map_vars>;
      exp _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Var>(_self->v())) {
            const auto &[v] = std::get<Var>(_self->v());
            _result = exp::var(f(v));
          } else {
            const auto &[b, body] = std::get<Let>(_self->v());
            const auto &[v, def] = *b;
            _stack.emplace_back(_after_first_map_vars{body.get(), v});
            _stack.emplace_back(_call{&def});
          }
        } else if (std::holds_alternative<_after_first_map_vars>(_popped)) {
          auto [body_ptr, v] =
              std::move(std::get<_after_first_map_vars>(_popped));
          _stack.pop_back();
          const exp &body = *body_ptr;
          _stack.emplace_back(_after_second_map_vars{v, std::move(_result)});
          _stack.emplace_back(_call{body_ptr});
        } else {
          auto [v, map_vars_result] =
              std::move(std::get<_after_second_map_vars>(_popped));
          _stack.pop_back();
          _result = exp::let(std::make_pair(f(v), std::move(map_vars_result)),
                             std::move(_result));
        }
      }
      return _result;
    }

    template <typename P, typename F, typename G>
    P exp_rec(F &&var, G &&let) const {
      return this->template exp_rect<P>(var, let);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P exp_rect(F &&var, G &&let) const {
      const exp *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const exp *_self;
      };

      struct _after_exp_rect {
        std::shared_ptr<std::pair<uint64_t, exp>> b;
        std::shared_ptr<exp> body;
      };

      using _frame = std::variant<_call, _after_exp_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Var>(_self->v())) {
            const auto &[v] = std::get<Var>(_self->v());
            _result = var(v);
          } else {
            const auto &[b, body] = std::get<Let>(_self->v());
            _stack.emplace_back(_after_exp_rect{b, body});
            _stack.emplace_back(_call{body.get()});
          }
        } else {
          auto [b, body] = std::move(std::get<_after_exp_rect>(_popped));
          _stack.pop_back();
          _result = let(*b, *body, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// The same with a separate binding type holding the definition.
  template <typename A> struct binding {
    // DATA
    uint64_t v_0;
    A def;

    // ACCESSORS
    binding<A> clone() const { return {v_0, def}; }

    // CREATORS
    static binding<A> bind(uint64_t v_0, A def) {
      return {v_0, std::move(def)};
    }

    template <typename T1, typename F> T1 binding_rec(F &&bind) const {
      return this->template binding_rect<T1>(bind);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const uint64_t &, const A &>
    T1 binding_rect(F &&bind) const {
      const auto &[v, def] = *this;
      return bind(v, def);
    }
  };

  struct bexp {
    // TYPES
    struct BVar {
      uint64_t v_0;
    };

    struct BLet {
      std::shared_ptr<binding<bexp>> b;
      std::shared_ptr<bexp> body;
    };

    using variant_t = std::variant<BVar, BLet>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    bexp() {}

    explicit bexp(BVar _v) : v_(std::move(_v)) {}

    explicit bexp(BLet _v) : v_(std::move(_v)) {}

    static bexp bvar(uint64_t v_0) { return bexp(BVar{v_0}); }

    static bexp blet(binding<bexp> b, crane::shared_child_slot<bexp> body) {
      return bexp(
          BLet{std::make_shared<binding<bexp>>(std::move(b)), body.take()});
    }

    // MANIPULATORS
    ~bexp() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<BVar>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<bexp>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<BLet>(&_v)) {
          if (_alt->b && _alt->b.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _stack.push_back(std::make_shared<bexp>(std::move(_alt->b->def)));
            _alt->b.reset();
          }
          if (_alt->body && _alt->body.use_count() == 1) {
            _stack.push_back(std::move(_alt->body));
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

    bexp(const bexp &) = default;
    bexp &operator=(const bexp &) = default;
    bexp(bexp &&) = default;
    bexp &operator=(bexp &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename F>
      requires std::is_invocable_r_v<uint64_t, F &, const uint64_t &> &&
               std::is_invocable_r_v<uint64_t, F &, uint64_t &>
    bexp map_bvars(F &&f) const {
      const bexp *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const bexp *_self;
      };

      struct _after_first_map_bvars {
        const bexp *body;
        uint64_t v;
      };

      struct _after_second_map_bvars {
        uint64_t v;
        bexp map_bvars_result;
      };

      using _frame =
          std::variant<_call, _after_first_map_bvars, _after_second_map_bvars>;
      bexp _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<BVar>(_self->v())) {
            const auto &[v] = std::get<BVar>(_self->v());
            _result = bexp::bvar(f(v));
          } else {
            const auto &[b, body] = std::get<BLet>(_self->v());
            const auto &[v, def] = *b;
            _stack.emplace_back(_after_first_map_bvars{body.get(), v});
            _stack.emplace_back(_call{&def});
          }
        } else if (std::holds_alternative<_after_first_map_bvars>(_popped)) {
          auto [body_ptr, v] =
              std::move(std::get<_after_first_map_bvars>(_popped));
          _stack.pop_back();
          const bexp &body = *body_ptr;
          _stack.emplace_back(_after_second_map_bvars{v, std::move(_result)});
          _stack.emplace_back(_call{body_ptr});
        } else {
          auto [v, map_bvars_result] =
              std::move(std::get<_after_second_map_bvars>(_popped));
          _stack.pop_back();
          _result =
              bexp::blet(binding<bexp>::bind(f(v), std::move(map_bvars_result)),
                         std::move(_result));
        }
      }
      return _result;
    }

    template <typename P, typename F, typename G>
    P bexp_rec(F &&bVar, G &&bLet) const {
      return this->template bexp_rect<P>(bVar, bLet);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P bexp_rect(F &&bVar, G &&bLet) const {
      const bexp *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const bexp *_self;
      };

      struct _after_bexp_rect {
        std::shared_ptr<binding<bexp>> b0;
        std::shared_ptr<bexp> body;
      };

      using _frame = std::variant<_call, _after_bexp_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<BVar>(_self->v())) {
            const auto &[v] = std::get<BVar>(_self->v());
            _result = bVar(v);
          } else {
            const auto &[b0, body] = std::get<BLet>(_self->v());
            _stack.emplace_back(_after_bexp_rect{b0, body});
            _stack.emplace_back(_call{body.get()});
          }
        } else {
          auto [b0, body] = std::move(std::get<_after_bexp_rect>(_popped));
          _stack.pop_back();
          _result = bLet(*b0, *body, std::move(_result));
        }
      }
      return _result;
    }
  };

  /// Two recursive calls directly in one constructor.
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

    template <typename F>
      requires std::is_invocable_r_v<uint64_t, F &, uint64_t &>
    tree map_tree(F &&f) const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_map_tree {
        uint64_t x;
        const tree *r;
      };

      struct _after_second_map_tree {
        uint64_t x;
        tree map_tree_result;
      };

      using _frame =
          std::variant<_call, _after_first_map_tree, _after_second_map_tree>;
      tree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Leaf>(_self->v())) {
            _result = tree::leaf();
          } else {
            const auto &[l, x, r] = std::get<Node>(_self->v());
            _stack.emplace_back(_after_first_map_tree{x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_map_tree>(_popped)) {
          auto [x, r_ptr] = std::move(std::get<_after_first_map_tree>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_map_tree{x, std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, map_tree_result] =
              std::move(std::get<_after_second_map_tree>(_popped));
          _stack.pop_back();
          _result =
              tree::node(std::move(map_tree_result), f(x), std::move(_result));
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

  /// One branch that tail modulo cons could take alone, one with two calls.
  struct term {
    // TYPES
    struct Lit {
      uint64_t n;
    };

    struct Neg {
      std::shared_ptr<term> t;
    };

    struct Add {
      std::shared_ptr<term> a;
      std::shared_ptr<term> b;
    };

    using variant_t = std::variant<Lit, Neg, Add>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    term() {}

    explicit term(Lit _v) : v_(std::move(_v)) {}

    explicit term(Neg _v) : v_(std::move(_v)) {}

    explicit term(Add _v) : v_(std::move(_v)) {}

    static term lit(uint64_t n) { return term(Lit{n}); }

    static term neg(crane::shared_child_slot<term> t) {
      return term(Neg{t.take()});
    }

    static term add(crane::shared_child_slot<term> a,
                    crane::shared_child_slot<term> b) {
      return term(Add{a.take(), b.take()});
    }

    // MANIPULATORS
    ~term() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Lit>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Neg>(&v_mut())) {
        if (!(_alt->t && _alt->t.use_count() == 1)) {
          return;
        }
      }
      if (auto *_alt = std::get_if<Add>(&v_mut())) {
        if (!((_alt->a && _alt->a.use_count() == 1) ||
              (_alt->b && _alt->b.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<term>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Neg>(&_v)) {
          if (_alt->t && _alt->t.use_count() == 1) {
            _stack.push_back(std::move(_alt->t));
          }
        }
        if (auto *_alt = std::get_if<Add>(&_v)) {
          if (_alt->a && _alt->a.use_count() == 1) {
            _stack.push_back(std::move(_alt->a));
          }
          if (_alt->b && _alt->b.use_count() == 1) {
            _stack.push_back(std::move(_alt->b));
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

    term(const term &) = default;
    term &operator=(const term &) = default;
    term(term &&) = default;
    term &operator=(term &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t eval() const {
      const term *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const term *_self;
      };

      struct _after_first_eval {
        const term *b;
      };

      struct _after_second_eval {
        uint64_t eval_result;
      };

      using _frame = std::variant<_call, _after_first_eval, _after_second_eval>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Lit>(_self->v())) {
            const auto &[n] = std::get<Lit>(_self->v());
            _result = std::move(n);
          } else if (std::holds_alternative<Neg>(_self->v())) {
            const auto &[t0] = std::get<Neg>(_self->v());
            _stack.emplace_back(_call{t0.get()});
          } else {
            const auto &[a, b] = std::get<Add>(_self->v());
            _stack.emplace_back(_after_first_eval{b.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_first_eval>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_eval>(_popped));
          _stack.pop_back();
          const term &b = *b_ptr;
          _stack.emplace_back(_after_second_eval{_result});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [eval_result] = std::move(std::get<_after_second_eval>(_popped));
          _stack.pop_back();
          _result = eval_result + _result;
        }
      }
      return _result;
    }

    term scale(uint64_t k) const {
      const term *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const term *_self;
      };

      struct _after_scale {};

      struct _after_first_scale {
        const term *b;
      };

      struct _after_second_scale {
        term scale_result;
      };

      using _frame = std::variant<_call, _after_scale, _after_first_scale,
                                  _after_second_scale>;
      term _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Lit>(_self->v())) {
            const auto &[n] = std::get<Lit>(_self->v());
            _result = term::lit(k * n);
          } else if (std::holds_alternative<Neg>(_self->v())) {
            const auto &[t0] = std::get<Neg>(_self->v());
            _stack.emplace_back(_after_scale{});
            _stack.emplace_back(_call{t0.get()});
          } else {
            const auto &[a, b] = std::get<Add>(_self->v());
            _stack.emplace_back(_after_first_scale{b.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_scale>(_popped)) {
          _stack.pop_back();
          _result = term::neg(std::move(_result));
        } else if (std::holds_alternative<_after_first_scale>(_popped)) {
          auto [b_ptr] = std::move(std::get<_after_first_scale>(_popped));
          _stack.pop_back();
          const term &b = *b_ptr;
          _stack.emplace_back(_after_second_scale{std::move(_result)});
          _stack.emplace_back(_call{b_ptr});
        } else {
          auto [scale_result] =
              std::move(std::get<_after_second_scale>(_popped));
          _stack.pop_back();
          _result = term::add(std::move(scale_result), std::move(_result));
        }
      }
      return _result;
    }

    template <typename P, typename F, typename G, typename H>
    P term_rec(F &&lit, G &&neg, H &&add) const {
      return this->template term_rect<P>(lit, neg, add);
    }

    template <typename P, typename F, typename G, typename H>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P term_rect(F &&lit, G &&neg, H &&add) const {
      const term *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const term *_self;
      };

      struct _after_term_rect {
        std::shared_ptr<term> t0;
      };

      struct _after_first_term_rect {
        std::shared_ptr<term> a;
        const term *b;
      };

      struct _after_second_term_rect {
        std::shared_ptr<term> a;
        const term *b;
        P term_rect_result;
      };

      using _frame =
          std::variant<_call, _after_term_rect, _after_first_term_rect,
                       _after_second_term_rect>;
      P _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Lit>(_self->v())) {
            const auto &[n] = std::get<Lit>(_self->v());
            _result = lit(n);
          } else if (std::holds_alternative<Neg>(_self->v())) {
            const auto &[t0] = std::get<Neg>(_self->v());
            _stack.emplace_back(_after_term_rect{t0});
            _stack.emplace_back(_call{t0.get()});
          } else {
            const auto &[a, b] = std::get<Add>(_self->v());
            _stack.emplace_back(_after_first_term_rect{a, b.get()});
            _stack.emplace_back(_call{a.get()});
          }
        } else if (std::holds_alternative<_after_term_rect>(_popped)) {
          auto [t0] = std::move(std::get<_after_term_rect>(_popped));
          _stack.pop_back();
          _result = neg(*t0, std::move(_result));
        } else if (std::holds_alternative<_after_first_term_rect>(_popped)) {
          auto [a, b_ptr] =
              std::move(std::get<_after_first_term_rect>(_popped));
          _stack.pop_back();
          const term &b = *b_ptr;
          _stack.emplace_back(
              _after_second_term_rect{std::move(a), &b, std::move(_result)});
          _stack.emplace_back(_call{b_ptr});
        } else {
          const term &b = *std::get<_after_second_term_rect>(_popped).b;
          auto [a, _, term_rect_result] =
              std::move(std::get<_after_second_term_rect>(_popped));
          _stack.pop_back();
          _result = add(*a, std::move(term_rect_result), b, std::move(_result));
        }
      }
      return _result;
    }
  };
};
