#pragma once
/// @file
/// Under `Set Crane Loopify`, `ie`'s `Sub` branch passes the by-value parameter
/// `env` to the partner `ilst` (from `ispec` spliced into it) and captures it
/// in the closure `ie env` beside that call. `ie`'s frame machine resumes only
/// after calls of `ie` itself; a call of a partner saves no frame, so `env` is
/// read again after it and is copied into `ilst`, not moved. Found in qedb
/// (Sql.Syntax.with_inline / reads_query: every WITH query read an emptied
/// environment). Expected: `t1 = 6` (3 + 3).

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <stdexcept>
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

  template <typename U>
    requires crane_convertible<A, const U &>
  List(const List<U> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                  : nullptr};
          }
        }()) {}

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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }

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

struct ParamMovedIntoDirectCall {
  struct expr;
  struct spec;
  struct lst;

  struct expr {
    // TYPES
    struct Leaf {
      uint64_t n;
    };

    struct Node {
      std::shared_ptr<expr> a;
      std::shared_ptr<expr> b;
    };

    struct Sub {
      std::shared_ptr<spec> s;
    };

    struct Bind {
      List<uint64_t> ns;
      std::shared_ptr<List<expr>> es;
      std::shared_ptr<expr> b;
    };

    using variant_t = std::variant<Leaf, Node, Sub, Bind>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    expr() {}

    explicit expr(Leaf _v) : v_(std::move(_v)) {}

    explicit expr(Node _v) : v_(std::move(_v)) {}

    explicit expr(Sub _v) : v_(std::move(_v)) {}

    explicit expr(Bind _v) : v_(std::move(_v)) {}

    static expr leaf(uint64_t n) { return expr(Leaf{n}); }

    static expr node(crane::shared_child_slot<expr> a,
                     crane::shared_child_slot<expr> b) {
      return expr(Node{a.take(), b.take()});
    }

    static expr sub(spec s) {
      return expr(Sub{std::make_shared<spec>(std::move(s))});
    }

    static expr bind(List<uint64_t> ns, List<expr> es,
                     crane::shared_child_slot<expr> b) {
      return expr(Bind{std::move(ns),
                       std::make_shared<List<expr>>(std::move(es)), b.take()});
    }

    // MANIPULATORS
    ~expr() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a && _alt->a.use_count() == 1) {
            _stack.push_back(std::move(_alt->a));
          }
          if (_alt->b && _alt->b.use_count() == 1) {
            _stack.push_back(std::move(_alt->b));
          }
        }
        if (auto *_alt = std::get_if<Sub>(&_v)) {
          if (_alt->s && _alt->s.use_count() == 1) {
            _stack.push_back(std::move(_alt->s));
          }
        }
        if (auto *_alt = std::get_if<Bind>(&_v)) {
          if (_alt->es && _alt->es.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->es.get();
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
            _alt->es.reset();
          }
          if (_alt->b && _alt->b.use_count() == 1) {
            _stack.push_back(std::move(_alt->b));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<expr>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<spec>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<spec::Spec0>(&_pv)) {
                if (_alt->l && _alt->l.use_count() == 1) {
                  _stack.push_back(std::move(_alt->l));
                }
                if (_alt->fs && _alt->fs.use_count() == 1) {
                  std::atomic_thread_fence(std::memory_order_acquire);
                  auto _lp = _alt->fs.get();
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
                  _alt->fs.reset();
                }
              }
            }
          } else {
            if (auto *_sp = crane::any_cast<std::shared_ptr<lst>>(&_cur)) {
              if (*_sp && _sp->use_count() == 1) {
                auto &_pv = (*_sp)->v_mut();
                if (auto *_alt = std::get_if<lst::Items>(&_pv)) {
                  if (_alt->xs && _alt->xs.use_count() == 1) {
                    std::atomic_thread_fence(std::memory_order_acquire);
                    auto _lp = _alt->xs.get();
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
                    _alt->xs.reset();
                  }
                }
              }
            }
          }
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
  };

  struct spec {
    // TYPES
    struct Spec0 {
      std::shared_ptr<lst> l;
      std::shared_ptr<List<expr>> fs;
    };

    using variant_t = std::variant<Spec0>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    spec() {}

    explicit spec(Spec0 _v) : v_(std::move(_v)) {}

    static spec spec0(lst l, List<expr> fs) {
      return spec(Spec0{std::make_shared<lst>(std::move(l)),
                        std::make_shared<List<expr>>(std::move(fs))});
    }

    // MANIPULATORS
    ~spec() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Spec0>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            _stack.push_back(std::move(_alt->l));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<spec>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<expr>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<expr::Node>(&_pv)) {
                if (_alt->a && _alt->a.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a));
                }
                if (_alt->b && _alt->b.use_count() == 1) {
                  _stack.push_back(std::move(_alt->b));
                }
              }
              if (auto *_alt = std::get_if<expr::Sub>(&_pv)) {
                if (_alt->s && _alt->s.use_count() == 1) {
                  _stack.push_back(std::move(_alt->s));
                }
              }
              if (auto *_alt = std::get_if<expr::Bind>(&_pv)) {
                if (_alt->b && _alt->b.use_count() == 1) {
                  _stack.push_back(std::move(_alt->b));
                }
              }
            }
          } else {
            if (auto *_sp = crane::any_cast<std::shared_ptr<lst>>(&_cur)) {
              if (*_sp && _sp->use_count() == 1) {
                auto &_pv = (*_sp)->v_mut();
              }
            }
          }
        }
      }
    }

    spec(const spec &) = default;
    spec &operator=(const spec &) = default;
    spec(spec &&) = default;
    spec &operator=(spec &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct lst {
    // TYPES
    struct Star {};

    struct Items {
      std::shared_ptr<List<expr>> xs;
    };

    using variant_t = std::variant<Star, Items>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    lst() {}

    explicit lst(Star _v) : v_(_v) {}

    explicit lst(Items _v) : v_(std::move(_v)) {}

    static lst star() { return lst(Star{}); }

    static lst items(List<expr> xs) {
      return lst(Items{std::make_shared<List<expr>>(std::move(xs))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G, typename H, typename I>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P expr_rect(F &&leaf, G &&node, H &&sub, I &&bind, const expr &e) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const expr *e;
    };

    struct _after_first_expr_rect {
      std::shared_ptr<expr> a;
      const expr *b;
    };

    struct _after_second_expr_rect {
      std::shared_ptr<expr> a;
      const expr *b;
      P expr_rect_result;
    };

    struct _after_expr_rect {
      List<uint64_t> ns;
      std::shared_ptr<List<expr>> es;
      std::shared_ptr<expr> b;
    };

    using _frame = std::variant<_call, _after_first_expr_rect,
                                _after_second_expr_rect, _after_expr_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&e});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const expr &e = *std::get<_call>(_popped).e;
        _stack.pop_back();
        if (std::holds_alternative<expr::Leaf>(e.v())) {
          const auto &[n] = std::get<expr::Leaf>(e.v());
          _result = leaf(n);
        } else if (std::holds_alternative<expr::Node>(e.v())) {
          const auto &[a, b] = std::get<expr::Node>(e.v());
          _stack.emplace_back(_after_first_expr_rect{a, b.get()});
          _stack.emplace_back(_call{a.get()});
        } else if (std::holds_alternative<expr::Sub>(e.v())) {
          const auto &[s] = std::get<expr::Sub>(e.v());
          _result = sub(*s);
        } else {
          const auto &[ns, es, b] = std::get<expr::Bind>(e.v());
          _stack.emplace_back(_after_expr_rect{ns, es, b});
          _stack.emplace_back(_call{b.get()});
        }
      } else if (std::holds_alternative<_after_first_expr_rect>(_popped)) {
        const expr &b = *std::get<_after_first_expr_rect>(_popped).b;
        auto [a, _] = std::move(std::get<_after_first_expr_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_expr_rect{std::move(a), &b, std::move(_result)});
        _stack.emplace_back(_call{&b});
      } else if (std::holds_alternative<_after_second_expr_rect>(_popped)) {
        const expr &b = *std::get<_after_second_expr_rect>(_popped).b;
        auto [a, _, expr_rect_result] =
            std::move(std::get<_after_second_expr_rect>(_popped));
        _stack.pop_back();
        _result = node(*a, std::move(expr_rect_result), b, std::move(_result));
      } else {
        auto [ns, es, b] = std::move(std::get<_after_expr_rect>(_popped));
        _stack.pop_back();
        _result = bind(ns, *es, *b, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F, typename G, typename H, typename I>
  static P expr_rec(F &&leaf, G &&node, H &&sub, I &&bind, const expr &e) {
    return expr_rect<P>(leaf, node, sub, bind, e);
  }

  template <typename P, typename F>
  static P spec_rect(F &&spec0, const spec &s) {
    const auto &[l, fs] = std::get<spec::Spec0>(s.v());
    return spec0(*l, *fs);
  }

  template <typename P, typename F>
  static P spec_rec(F &&spec0, const spec &s) {
    return spec_rect<P>(spec0, s);
  }

  template <typename P, typename F>
  static P lst_rect(P star, F &&items, const lst &l) {
    if (std::holds_alternative<lst::Star>(l.v())) {
      return star;
    }
    const auto &[xs] = std::get<lst::Items>(l.v());
    return items(*xs);
  }

  template <typename P, typename F>
  static P lst_rec(P star, F &&items, const lst &l) {
    return lst_rect<P>(std::move(star), items, l);
  }

  static expr ie(List<uint64_t> env, const expr &e);
  static spec ispec(List<uint64_t> env, const spec &s);
  static lst ilst(List<uint64_t> env, const lst &l);
  static uint64_t total(const expr &e);
  static inline const uint64_t t1 = total(
      ie(List<uint64_t>::of({1, 2, 3}),
         expr::sub(spec::spec0(
             lst::items(List<expr>::cons(expr::leaf(0), List<expr>::nil())),
             List<expr>::cons(expr::leaf(0), List<expr>::nil())))));
};
