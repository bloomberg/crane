#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <algorithm>
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <type_traits>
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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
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
      std::size_t _pending = 0;
      const custom_list<A> *cur = this;
      while (const auto *c = std::get_if<Ccons>(&cur->v())) {
        const auto &[_, rest] = *c;
        ++_pending;
        cur = rest.get();
      }
      return _pending;
    }

    template <typename T1, typename F>
    T1 custom_list_rec(T1 cnil0, F &&ccons0) const {
      return this->template custom_list_rect<T1>(std::move(cnil0), ccons0);
    }

    template <typename T1, typename F>
    T1 custom_list_rect(T1 cnil0, F &&ccons0) const {
      const custom_list<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const custom_list<A> *_self;
      };

      struct _after_custom_list_rect {
        A a;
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
          if (std::holds_alternative<Cnil>(_self->v())) {
            _result = cnil0;
          } else {
            const auto &[a, c0] = std::get<Ccons>(_self->v());
            _stack.emplace_back(_after_custom_list_rect{a, c0});
            _stack.emplace_back(_call{c0.get()});
          }
        } else {
          auto [a, c0] = std::move(std::get<_after_custom_list_rect>(_popped));
          _stack.pop_back();
          _result = ccons0(a, *c0, std::move(_result));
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
      const auto &[_, children] = std::get<Node>(this->v());
      return children->custom_list_length();
    }

    A root() const {
      const auto &[x, _] = std::get<Node>(this->v());
      return x;
    }

    template <typename T1, typename F> T1 rose_rec(F &&node) const {
      return this->template rose_rect<T1>(node);
    }

    template <typename T1, typename F> T1 rose_rect(F &&node) const {
      const auto &[a, c] = std::get<Node>(this->v());
      return node(a, *c);
    }
  };

  static rose<uint64_t> leaf(uint64_t n);
  static inline const rose<uint64_t> small_tree = rose<uint64_t>::node(
      1, custom_list<rose<uint64_t>>::ccons(
             leaf(2), custom_list<rose<uint64_t>>::ccons(
                          leaf(3), custom_list<rose<uint64_t>>::cnil())));
  static inline const rose<uint64_t> bigger_tree = rose<uint64_t>::node(
      1, custom_list<rose<uint64_t>>::ccons(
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

    template <typename F>
      requires std::is_invocable_r_v<uint64_t, F &, const uint64_t &>
    expr lit_map(F &&f) const {
      if (std::holds_alternative<Lit>(this->v())) {
        const auto &[n] = std::get<Lit>(this->v());
        return expr::lit(f(n));
      } else if (std::holds_alternative<Add>(this->v())) {
        const auto &[es] = std::get<Add>(this->v());
        List<expr> _tmp3;
        auto aux = [&](const List<expr> &l) -> List<expr> {
          // _stack holds the calls still to run and the work left after each.
          struct _call {
            const List<expr> *l;
          };

          struct _after_aux {
            expr _tmp2;
          };

          using _frame = std::variant<_call, _after_aux>;
          List<expr> _result{};
          crane::nested_stack<_frame> _stack;
          _stack.emplace_back(_call{&l});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              const List<expr> &l = *std::get<_call>(_popped).l;
              _stack.pop_back();
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                _result = List<expr>::nil();
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                _stack.emplace_back(_after_aux{e_.lit_map(f)});
                _stack.emplace_back(_call{rest.get()});
              }
            } else {
              auto [_tmp2_saved] = std::move(std::get<_after_aux>(_popped));
              _stack.pop_back();
              _result =
                  List<expr>::cons(std::move(_tmp2_saved), std::move(_result));
            }
          }
          return _result;
        };
        _tmp3 = aux(*es);
        return expr::add(std::move(_tmp3));
      } else {
        const auto &[es] = std::get<Mul>(this->v());
        List<expr> _tmp6;
        auto aux = [&](const List<expr> &l) -> List<expr> {
          // _stack holds the calls still to run and the work left after each.
          struct _call {
            const List<expr> *l;
          };

          struct _after_aux {
            expr _tmp5;
          };

          using _frame = std::variant<_call, _after_aux>;
          List<expr> _result{};
          crane::nested_stack<_frame> _stack;
          _stack.emplace_back(_call{&l});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              const List<expr> &l = *std::get<_call>(_popped).l;
              _stack.pop_back();
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                _result = List<expr>::nil();
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                _stack.emplace_back(_after_aux{e_.lit_map(f)});
                _stack.emplace_back(_call{rest.get()});
              }
            } else {
              auto [_tmp5_saved] = std::move(std::get<_after_aux>(_popped));
              _stack.pop_back();
              _result =
                  List<expr>::cons(std::move(_tmp5_saved), std::move(_result));
            }
          }
          return _result;
        };
        _tmp6 = aux(*es);
        return expr::mul(std::move(_tmp6));
      }
    }

    List<uint64_t> literals() const {
      if (std::holds_alternative<Lit>(this->v())) {
        const auto &[n] = std::get<Lit>(this->v());
        return List<uint64_t>::cons(n, List<uint64_t>::nil());
      } else if (std::holds_alternative<Add>(this->v())) {
        const auto &[es] = std::get<Add>(this->v());
        const List<expr> &l = *es;

        // _stack holds the calls still to run and the work left after each.
        struct _call {
          const List<expr> *l;
        };

        struct _after_aux {
          List<uint64_t> _tmp2;
        };

        using _frame = std::variant<_call, _after_aux>;
        List<uint64_t> _result{};
        crane::nested_stack<_frame> _stack;
        _stack.emplace_back(_call{&l});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            const List<expr> &l = *std::get<_call>(_popped).l;
            _stack.pop_back();
            if (std::holds_alternative<List<expr>::Nil>(l.v())) {
              _result = List<uint64_t>::nil();
            } else {
              const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
              _stack.emplace_back(_after_aux{e_.literals()});
              _stack.emplace_back(_call{rest.get()});
            }
          } else {
            auto [_tmp2_saved] = std::move(std::get<_after_aux>(_popped));
            _stack.pop_back();
            _result = _tmp2_saved.app(std::move(_result));
          }
        }
        return _result;
      } else {
        const auto &[es] = std::get<Mul>(this->v());
        const List<expr> &l0 = *es;

        // _stack holds the calls still to run and the work left after each.
        struct _call {
          const List<expr> *l;
        };

        struct _after_aux {
          List<uint64_t> _tmp4;
        };

        using _frame = std::variant<_call, _after_aux>;
        List<uint64_t> _result0{};
        crane::nested_stack<_frame> _stack0;
        _stack0.emplace_back(_call{&l0});
        while (!_stack0.empty()) {
          _frame &_popped = _stack0.back();
          if (std::holds_alternative<_call>(_popped)) {
            const List<expr> &l0 = *std::get<_call>(_popped).l;
            _stack0.pop_back();
            if (std::holds_alternative<List<expr>::Nil>(l0.v())) {
              _result0 = List<uint64_t>::nil();
            } else {
              const auto &[e_, rest] = std::get<List<expr>::Cons>(l0.v());
              _stack0.emplace_back(_after_aux{e_.literals()});
              _stack0.emplace_back(_call{rest.get()});
            }
          } else {
            auto [_tmp4_saved] = std::move(std::get<_after_aux>(_popped));
            _stack0.pop_back();
            _result0 = _tmp4_saved.app(std::move(_result0));
          }
        }
        return _result0;
      }
    }

    uint64_t expr_depth() const {
      if (std::holds_alternative<Lit>(this->v())) {
        return 0;
      } else if (std::holds_alternative<Add>(this->v())) {
        const auto &[es] = std::get<Add>(this->v());
        uint64_t _tmp3;
        auto aux = [&](const List<expr> &l) -> uint64_t {
          // _stack holds the calls still to run and the work left after each.
          struct _call {
            const List<expr> *l;
          };

          struct _after_aux {
            uint64_t _tmp2;
          };

          using _frame = std::variant<_call, _after_aux>;
          uint64_t _result{};
          crane::nested_stack<_frame> _stack;
          _stack.emplace_back(_call{&l});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              const List<expr> &l = *std::get<_call>(_popped).l;
              _stack.pop_back();
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                _result = 0;
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                _stack.emplace_back(_after_aux{e_.expr_depth()});
                _stack.emplace_back(_call{rest.get()});
              }
            } else {
              auto [_tmp2_saved] = std::move(std::get<_after_aux>(_popped));
              _stack.pop_back();
              _result = std::max(_tmp2_saved, _result);
            }
          }
          return _result;
        };
        _tmp3 = aux(*es);
        return _tmp3 + 1;
      } else {
        const auto &[es] = std::get<Mul>(this->v());
        uint64_t _tmp6;
        auto aux = [&](const List<expr> &l) -> uint64_t {
          // _stack holds the calls still to run and the work left after each.
          struct _call {
            const List<expr> *l;
          };

          struct _after_aux {
            uint64_t _tmp5;
          };

          using _frame = std::variant<_call, _after_aux>;
          uint64_t _result{};
          crane::nested_stack<_frame> _stack;
          _stack.emplace_back(_call{&l});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              const List<expr> &l = *std::get<_call>(_popped).l;
              _stack.pop_back();
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                _result = 0;
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                _stack.emplace_back(_after_aux{e_.expr_depth()});
                _stack.emplace_back(_call{rest.get()});
              }
            } else {
              auto [_tmp5_saved] = std::move(std::get<_after_aux>(_popped));
              _stack.pop_back();
              _result = std::max(_tmp5_saved, _result);
            }
          }
          return _result;
        };
        _tmp6 = aux(*es);
        return _tmp6 + 1;
      }
    }

    uint64_t expr_size() const {
      if (std::holds_alternative<Lit>(this->v())) {
        return 1;
      } else if (std::holds_alternative<Add>(this->v())) {
        const auto &[es] = std::get<Add>(this->v());
        uint64_t _tmp3;
        auto aux = [&](const List<expr> &l) -> uint64_t {
          // _stack holds the calls still to run and the work left after each.
          struct _call {
            const List<expr> *l;
          };

          struct _after_aux {
            uint64_t _tmp2;
          };

          using _frame = std::variant<_call, _after_aux>;
          uint64_t _result{};
          crane::nested_stack<_frame> _stack;
          _stack.emplace_back(_call{&l});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              const List<expr> &l = *std::get<_call>(_popped).l;
              _stack.pop_back();
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                _result = 0;
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                _stack.emplace_back(_after_aux{e_.expr_size()});
                _stack.emplace_back(_call{rest.get()});
              }
            } else {
              auto [_tmp2_saved] = std::move(std::get<_after_aux>(_popped));
              _stack.pop_back();
              _result = _tmp2_saved + _result;
            }
          }
          return _result;
        };
        _tmp3 = aux(*es);
        return _tmp3 + 1;
      } else {
        const auto &[es] = std::get<Mul>(this->v());
        uint64_t _tmp6;
        auto aux = [&](const List<expr> &l) -> uint64_t {
          // _stack holds the calls still to run and the work left after each.
          struct _call {
            const List<expr> *l;
          };

          struct _after_aux {
            uint64_t _tmp5;
          };

          using _frame = std::variant<_call, _after_aux>;
          uint64_t _result{};
          crane::nested_stack<_frame> _stack;
          _stack.emplace_back(_call{&l});
          while (!_stack.empty()) {
            _frame &_popped = _stack.back();
            if (std::holds_alternative<_call>(_popped)) {
              const List<expr> &l = *std::get<_call>(_popped).l;
              _stack.pop_back();
              if (std::holds_alternative<List<expr>::Nil>(l.v())) {
                _result = 0;
              } else {
                const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
                _stack.emplace_back(_after_aux{e_.expr_size()});
                _stack.emplace_back(_call{rest.get()});
              }
            } else {
              auto [_tmp5_saved] = std::move(std::get<_after_aux>(_popped));
              _stack.pop_back();
              _result = _tmp5_saved + _result;
            }
          }
          return _result;
        };
        _tmp6 = aux(*es);
        return _tmp6 + 1;
      }
    }

    uint64_t eval() const {
      if (std::holds_alternative<Lit>(this->v())) {
        const auto &[n] = std::get<Lit>(this->v());
        return n;
      } else if (std::holds_alternative<Add>(this->v())) {
        const auto &[es] = std::get<Add>(this->v());
        const List<expr> &l = *es;

        // _stack holds the calls still to run and the work left after each.
        struct _call {
          const List<expr> *l;
        };

        struct _after_sum_all {
          uint64_t _tmp2;
        };

        using _frame = std::variant<_call, _after_sum_all>;
        uint64_t _result{};
        crane::nested_stack<_frame> _stack;
        _stack.emplace_back(_call{&l});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            const List<expr> &l = *std::get<_call>(_popped).l;
            _stack.pop_back();
            if (std::holds_alternative<List<expr>::Nil>(l.v())) {
              _result = 0;
            } else {
              const auto &[e_, rest] = std::get<List<expr>::Cons>(l.v());
              _stack.emplace_back(_after_sum_all{e_.eval()});
              _stack.emplace_back(_call{rest.get()});
            }
          } else {
            auto [_tmp2_saved] = std::move(std::get<_after_sum_all>(_popped));
            _stack.pop_back();
            _result = _tmp2_saved + _result;
          }
        }
        return _result;
      } else {
        const auto &[es] = std::get<Mul>(this->v());
        const List<expr> &l0 = *es;

        // _stack holds the calls still to run and the work left after each.
        struct _call {
          const List<expr> *l;
        };

        struct _after_prod_all {
          uint64_t _tmp4;
        };

        using _frame = std::variant<_call, _after_prod_all>;
        uint64_t _result0{};
        crane::nested_stack<_frame> _stack0;
        _stack0.emplace_back(_call{&l0});
        while (!_stack0.empty()) {
          _frame &_popped = _stack0.back();
          if (std::holds_alternative<_call>(_popped)) {
            const List<expr> &l0 = *std::get<_call>(_popped).l;
            _stack0.pop_back();
            if (std::holds_alternative<List<expr>::Nil>(l0.v())) {
              _result0 = 1;
            } else {
              const auto &[e_, rest] = std::get<List<expr>::Cons>(l0.v());
              _stack0.emplace_back(_after_prod_all{e_.eval()});
              _stack0.emplace_back(_call{rest.get()});
            }
          } else {
            auto [_tmp4_saved] = std::move(std::get<_after_prod_all>(_popped));
            _stack0.pop_back();
            _result0 = _tmp4_saved * _result0;
          }
        }
        return _result0;
      }
    }

    template <typename P, typename F, typename G, typename H>
    P expr_rec(F &&lit, G &&add, H &&mul) const {
      return this->template expr_rect<P>(lit, add, mul);
    }

    template <typename P, typename F, typename G, typename H>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P expr_rect(F &&lit, G &&add, H &&mul) const {
      if (std::holds_alternative<Lit>(this->v())) {
        const auto &[n] = std::get<Lit>(this->v());
        return lit(n);
      } else if (std::holds_alternative<Add>(this->v())) {
        const auto &[l] = std::get<Add>(this->v());
        return add(*l);
      } else {
        const auto &[l] = std::get<Mul>(this->v());
        return mul(*l);
      }
    }
  };

  static inline const expr test_add =
      expr::add(List<expr>::of({expr::lit(1), expr::lit(2), expr::lit(3)}));
  static inline const expr test_mul =
      expr::mul(List<expr>::of({expr::lit(2), expr::lit(3), expr::lit(4)}));
  static inline const expr test_nested = expr::mul(List<expr>::cons(
      expr::add(List<expr>::cons(
          expr::lit(1), List<expr>::cons(expr::lit(2), List<expr>::nil()))),
      List<expr>::cons(
          expr::add(List<expr>::cons(
              expr::lit(3), List<expr>::cons(expr::lit(4), List<expr>::nil()))),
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
