#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
#include <cstddef>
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

struct NestedInd {
  template <typename A> struct custom_list {
    // TYPES
    struct Cnil {};

    struct Ccons {
      A a0;
      std::shared_ptr<custom_list<A>> a1;
    };

    using variant_t = std::variant<Cnil, Ccons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    custom_list() {}

    explicit custom_list(Cnil _v) : v_(_v) {}

    explicit custom_list(Ccons _v) : v_(std::move(_v)) {}

    static custom_list<A> cnil() { return custom_list<A>(Cnil{}); }

    static custom_list<A> ccons(A a0,
                                crane::shared_child_slot<custom_list<A>> a1) {
      return custom_list<A>(Ccons{std::move(a0), a1.take()});
    }

    // MANIPULATORS
    ~custom_list() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<custom_list<A>> {
        if (auto *_alt = std::get_if<Ccons>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a1);
          }
        }
        return nullptr;
      };
      std::shared_ptr<custom_list<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    custom_list(const custom_list &) = default;
    custom_list &operator=(const custom_list &) = default;
    custom_list(custom_list &&) = default;
    custom_list &operator=(custom_list &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    uint64_t custom_list_length() const {
      // Loop replaces the recursion; _pending counts the calls still to finish.
      std::size_t _pending = 0;
      const custom_list<A> *cur = this;
      while (true) {
        auto &&_sv = *cur;
        if (std::holds_alternative<typename custom_list<A>::Cnil>(_sv.v())) {
          uint64_t _result = 0;
          while (_pending != 0) {
            ++_result;
            --_pending;
          }
          return _result;
        } else {
          const auto &[_, rest] =
              std::get<typename custom_list<A>::Ccons>(_sv.v());
          ++_pending;
          cur = rest.get();
        }
      }
    }

    template <typename T1, typename F1>
    T1 custom_list_rec(T1 f, F1 &&f0) const {
      return this->template custom_list_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1>
    T1 custom_list_rect(T1 f, F1 &&f0) const {
      const custom_list<A> *_self = this;

      // Explicit stack for the non-tail recursion of custom_list_rect.
      struct _call {
        const custom_list<A> *_self;
      };

      struct _after_custom_list_rect {
        A y;
        std::shared_ptr<custom_list<A>> c0;
      };

      using _frame = std::variant<_call, _after_custom_list_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          auto &&_sv = *_self;
          if (std::holds_alternative<typename custom_list<A>::Cnil>(_sv.v())) {
            _result = f;
          } else {
            const auto &[y, c0] =
                std::get<typename custom_list<A>::Ccons>(_sv.v());
            _stack.emplace_back(_after_custom_list_rect{y, c0});
            _stack.emplace_back(_call{c0.get()});
          }
        } else {
          auto [y, c0] = std::move(std::get<_after_custom_list_rect>(_popped));
          _stack.pop_back();
          _result = f0(y, *c0, std::move(_result));
        }
      }
      return _result;
    }
  };

  template <typename A> struct rose {
    // TYPES
    struct Node {
      A a0;
      std::shared_ptr<custom_list<rose<A>>> a1;
    };

    using variant_t = std::variant<Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rose() {}

    explicit rose(Node _v) : v_(std::move(_v)) {}

    static rose<A> node(A a0, custom_list<rose<A>> a1) {
      return rose<A>(
          Node{std::move(a0),
               std::make_shared<custom_list<rose<A>>>(std::move(a1))});
    }

    // MANIPULATORS
    ~rose() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<std::shared_ptr<rose<A>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (std::holds_alternative<typename custom_list<rose<A>>::Ccons>(
                       _lp->v())) {
              auto &_lc =
                  std::get<typename custom_list<rose<A>>::Ccons>(_lp->v_mut());
              _stack.push_back(std::make_shared<rose<A>>(std::move(_lc.a0)));
              if (_lc.a1 && _lc.a1.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.a1.get();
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

    uint64_t children_count() const {
      const auto &[_, children] = std::get<typename rose<A>::Node>(this->v());
      return children->custom_list_length();
    }

    A root() const {
      const auto &[x, _] = std::get<typename rose<A>::Node>(this->v());
      return x;
    }

    template <typename T1, typename F0> T1 rose_rec(F0 &&f) const {
      return this->template rose_rect<T1>(f);
    }

    template <typename T1, typename F0> T1 rose_rect(F0 &&f) const {
      const auto &[a, c] = std::get<typename rose<A>::Node>(this->v());
      return f(a, *c);
    }
  };

  static rose<uint64_t> leaf(uint64_t n);
  static inline const rose<uint64_t> small_tree = rose<uint64_t>::node(
      UINT64_C(1),
      custom_list<rose<uint64_t>>::ccons(
          leaf(2), custom_list<rose<uint64_t>>::ccons(
                       leaf(3), custom_list<rose<uint64_t>>::cnil())));
  static inline const rose<uint64_t> bigger_tree = rose<uint64_t>::node(
      UINT64_C(1),
      custom_list<rose<uint64_t>>::ccons(
          small_tree, custom_list<rose<uint64_t>>::ccons(
                          leaf(4), custom_list<rose<uint64_t>>::cnil())));
  static inline const uint64_t test_root_leaf = leaf(5).root();
  static inline const uint64_t test_root_small = small_tree.root();
  static inline const uint64_t test_children_leaf = leaf(5).children_count();
  static inline const uint64_t test_children_small =
      small_tree.children_count();
  static inline const uint64_t test_children_bigger =
      bigger_tree.children_count();

  struct expr {
    // TYPES
    struct Lit {
      uint64_t a0;
    };

    struct Add {
      std::shared_ptr<List<expr>> a0;
    };

    struct Mul {
      std::shared_ptr<List<expr>> a0;
    };

    using variant_t = std::variant<Lit, Add, Mul>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Lit _v) : v_(std::move(_v)) {}

    explicit expr(Add _v) : v_(std::move(_v)) {}

    explicit expr(Mul _v) : v_(std::move(_v)) {}

    static expr lit(uint64_t a0) { return expr(Lit{a0}); }

    static expr add(List<expr> a0) {
      return expr(Add{std::make_shared<List<expr>>(std::move(a0))});
    }

    static expr mul(List<expr> a0) {
      return expr(Mul{std::make_shared<List<expr>>(std::move(a0))});
    }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Lit>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<expr>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Add>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a0.get();
            while (std::holds_alternative<List<expr>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<expr>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<expr>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->a0.reset();
          }
        }
        if (auto *_alt = std::get_if<Mul>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a0.get();
            while (std::holds_alternative<List<expr>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<expr>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<expr>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->a0.reset();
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

    template <typename F0>
      requires std::is_invocable_r_v<uint64_t, F0 &, const uint64_t &>
    expr lit_map(F0 &&f) const {
      if (std::holds_alternative<expr::Lit>(this->v())) {
        const auto &[n] = std::get<expr::Lit>(this->v());
        return expr::lit(f(n));
      } else if (std::holds_alternative<expr::Add>(this->v())) {
        const auto &[es] = std::get<expr::Add>(this->v());
        List<expr> _tmp3;
        auto aux_impl =
            [&](auto &_self_aux, const List<expr> &l) -> List<expr> {
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                return List<expr>::nil();
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                return List<expr>::cons(e_.lit_map(f),
                                        _self_aux(_self_aux, *rest));
              }
            };
        auto aux = [&](const List<expr> &l) -> List<expr> {
          return aux_impl(aux_impl, l);
        };
        _tmp3 = aux(*es);
        return expr::add(std::move(_tmp3));
      } else {
        const auto &[es] = std::get<expr::Mul>(this->v());
        List<expr> _tmp6;
        auto aux_impl =
            [&](auto &_self_aux, const List<expr> &l) -> List<expr> {
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                return List<expr>::nil();
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                return List<expr>::cons(e_.lit_map(f),
                                        _self_aux(_self_aux, *rest));
              }
            };
        auto aux = [&](const List<expr> &l) -> List<expr> {
          return aux_impl(aux_impl, l);
        };
        _tmp6 = aux(*es);
        return expr::mul(std::move(_tmp6));
      }
    }

    List<uint64_t> literals() const {
      if (std::holds_alternative<expr::Lit>(this->v())) {
        const auto &[n] = std::get<expr::Lit>(this->v());
        return List<uint64_t>::cons(n, List<uint64_t>::nil());
      } else if (std::holds_alternative<expr::Add>(this->v())) {
        const auto &[es] = std::get<expr::Add>(this->v());
        auto aux_impl =
            [](auto &_self_aux, const List<expr> &l) -> List<uint64_t> {
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                return List<uint64_t>::nil();
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                return e_.literals().app(_self_aux(_self_aux, *rest));
              }
            };
        const List<expr> &l0 = *es;
        return aux_impl(aux_impl, l0);
      } else {
        const auto &[es] = std::get<expr::Mul>(this->v());
        auto aux_impl =
            [](auto &_self_aux, const List<expr> &l) -> List<uint64_t> {
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                return List<uint64_t>::nil();
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                return e_.literals().app(_self_aux(_self_aux, *rest));
              }
            };
        const List<expr> &l1 = *es;
        return aux_impl(aux_impl, l1);
      }
    }

    uint64_t expr_depth() const {
      if (std::holds_alternative<expr::Lit>(this->v())) {
        return 0;
      } else if (std::holds_alternative<expr::Add>(this->v())) {
        const auto &[es] = std::get<expr::Add>(this->v());
        uint64_t _tmp3;
        auto aux_impl = [](auto &_self_aux, const List<expr> &l) -> uint64_t {
          if (std::holds_alternative<List<expr>::Nil>(l.v())) {
            return 0;
          } else {
            const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
            return std::max(e_.expr_depth(), _self_aux(_self_aux, *rest));
          }
        };
        auto aux = [&](const List<expr> &l) -> uint64_t {
          return aux_impl(aux_impl, l);
        };
        _tmp3 = aux(*es);
        return _tmp3 + 1;
      } else {
        const auto &[es] = std::get<expr::Mul>(this->v());
        uint64_t _tmp6;
        auto aux_impl = [](auto &_self_aux, const List<expr> &l) -> uint64_t {
          if (std::holds_alternative<List<expr>::Nil>(l.v())) {
            return 0;
          } else {
            const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
            return std::max(e_.expr_depth(), _self_aux(_self_aux, *rest));
          }
        };
        auto aux = [&](const List<expr> &l) -> uint64_t {
          return aux_impl(aux_impl, l);
        };
        _tmp6 = aux(*es);
        return _tmp6 + 1;
      }
    }

    uint64_t expr_size() const {
      if (std::holds_alternative<expr::Lit>(this->v())) {
        return 1;
      } else if (std::holds_alternative<expr::Add>(this->v())) {
        const auto &[es] = std::get<expr::Add>(this->v());
        uint64_t _tmp3;
        auto aux_impl = [](auto &_self_aux, const List<expr> &l) -> uint64_t {
          if (std::holds_alternative<List<expr>::Nil>(l.v())) {
            return 0;
          } else {
            const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
            return e_.expr_size() + _self_aux(_self_aux, *rest);
          }
        };
        auto aux = [&](const List<expr> &l) -> uint64_t {
          return aux_impl(aux_impl, l);
        };
        _tmp3 = aux(*es);
        return _tmp3 + 1;
      } else {
        const auto &[es] = std::get<expr::Mul>(this->v());
        uint64_t _tmp6;
        auto aux_impl = [](auto &_self_aux, const List<expr> &l) -> uint64_t {
          if (std::holds_alternative<List<expr>::Nil>(l.v())) {
            return 0;
          } else {
            const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
            return e_.expr_size() + _self_aux(_self_aux, *rest);
          }
        };
        auto aux = [&](const List<expr> &l) -> uint64_t {
          return aux_impl(aux_impl, l);
        };
        _tmp6 = aux(*es);
        return _tmp6 + 1;
      }
    }

    uint64_t eval() const {
      if (std::holds_alternative<expr::Lit>(this->v())) {
        const auto &[n] = std::get<expr::Lit>(this->v());
        return n;
      } else if (std::holds_alternative<expr::Add>(this->v())) {
        const auto &[es] = std::get<expr::Add>(this->v());
        auto sum_all_impl =
            [](auto &_self_sum_all, const List<expr> &l) -> uint64_t {
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                return 0;
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                return e_.eval() + _self_sum_all(_self_sum_all, *rest);
              }
            };
        const List<expr> &l0 = *es;
        return sum_all_impl(sum_all_impl, l0);
      } else {
        const auto &[es] = std::get<expr::Mul>(this->v());
        auto prod_all_impl =
            [](auto &_self_prod_all, const List<expr> &l) -> uint64_t {
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                return 1;
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                return e_.eval() * _self_prod_all(_self_prod_all, *rest);
              }
            };
        const List<expr> &l1 = *es;
        return prod_all_impl(prod_all_impl, l1);
      }
    }

    template <typename P, typename F0, typename F1, typename F2>
    P expr_rec(F0 &&f, F1 &&f0, F2 &&f1) const {
      return this->template expr_rect<P>(f, f0, f1);
    }

    template <typename P, typename F0, typename F1, typename F2>
      requires std::is_invocable_r_v<P, F0 &, const uint64_t &>
    P expr_rect(F0 &&f, F1 &&f0, F2 &&f1) const {
      if (std::holds_alternative<expr::Lit>(this->v())) {
        const auto &[n] = std::get<expr::Lit>(this->v());
        return f(n);
      } else if (std::holds_alternative<expr::Add>(this->v())) {
        const auto &[l] = std::get<expr::Add>(this->v());
        return f0(*l);
      } else {
        const auto &[l] = std::get<expr::Mul>(this->v());
        return f1(*l);
      }
    }
  };

  static inline const expr test_add = expr::add(List<expr>::cons(
      expr::lit(UINT64_C(1)),
      List<expr>::cons(
          expr::lit(UINT64_C(2)),
          List<expr>::cons(expr::lit(UINT64_C(3)), List<expr>::nil()))));
  static inline const expr test_mul = expr::mul(List<expr>::cons(
      expr::lit(UINT64_C(2)),
      List<expr>::cons(
          expr::lit(UINT64_C(3)),
          List<expr>::cons(expr::lit(UINT64_C(4)), List<expr>::nil()))));
  static inline const expr test_nested = expr::mul(List<expr>::cons(
      expr::add(List<expr>::cons(
          expr::lit(UINT64_C(1)),
          List<expr>::cons(expr::lit(UINT64_C(2)), List<expr>::nil()))),
      List<expr>::cons(
          expr::add(List<expr>::cons(
              expr::lit(UINT64_C(3)),
              List<expr>::cons(expr::lit(UINT64_C(4)), List<expr>::nil()))),
          List<expr>::nil())));
  static inline const uint64_t test_eval_add = test_add.eval();
  static inline const uint64_t test_eval_mul = test_mul.eval();
  static inline const uint64_t test_eval_nested = test_nested.eval();
  static inline const uint64_t test_size_nested = test_nested.expr_size();
  static inline const uint64_t test_depth_nested = test_nested.expr_depth();
  static inline const List<uint64_t> test_literals = test_nested.literals();
  static inline const uint64_t test_doubled =
      test_nested.lit_map([](uint64_t n) { return n * 2; }).eval();
  static inline const std::pair<
      std::pair<
          std::pair<
              std::pair<
                  std::pair<
                      std::pair<
                          std::pair<
                              std::pair<
                                  std::pair<
                                      std::pair<std::pair<uint64_t, uint64_t>,
                                                uint64_t>,
                                      uint64_t>,
                                  uint64_t>,
                              uint64_t>,
                          uint64_t>,
                      uint64_t>,
                  uint64_t>,
              uint64_t>,
          List<uint64_t>>,
      uint64_t> t = std::make_pair(
      std::make_pair(
          std::make_pair(
              std::make_pair(
                  std::make_pair(
                      std::make_pair(
                          std::make_pair(
                              std::make_pair(
                                  std::make_pair(
                                      std::make_pair(
                                          std::make_pair(test_root_leaf,
                                                         test_root_small),
                                          test_children_leaf),
                                      test_children_small),
                                  test_children_bigger),
                              test_eval_add),
                          test_eval_mul),
                      test_eval_nested),
                  test_size_nested),
              test_depth_nested),
          test_literals),
      test_doubled);
};
