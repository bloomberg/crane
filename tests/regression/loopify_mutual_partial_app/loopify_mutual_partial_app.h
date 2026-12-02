#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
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

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Tail recursion as a loop.
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = std::get<typename List<A>::Cons>(_sv.v());
        cur = l0.get();
        cur_a0 = f(std::move(cur_a0), b);
      }
    }
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, const A &>
  List<T1> map(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a), nullptr);
        List<T1> &_node =
            _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

/// A polymorphic mutual traversal in the shape of Vellvm's `Traversal.ft_exp` /
/// `ft_metadata`: a class parameter (`Endo`), a function parameter `f`, a local
/// closure over the recursion (`ftpair`), and the mutual partner partially
/// applied under `map` (`map (ft_md U V f) l`). With `Set Crane Loopify` the
/// generated loop binds a non-const lvalue reference to a moved temporary
/// ("non-const lvalue reference to type '(lambda ...)' cannot bind to a
/// temporary") and calls `ft_e` with arguments it has no overload for.
///
/// `loopify_mutual_result_types` (fixed in a9df8ed7e) is the same pair without
/// the parameters; this is what is left of Vellvm's global `Set Crane Loopify`
/// on 19ffa36ec: all 4 of its remaining errors.

template <typename I, typename T>
concept Endo = requires {
  { I::endo(std::declval<T>()) } -> std::convertible_to<T>;
};

struct LoopifyMutualPartialApp {
  template <typename EndoI, typename T>
    requires Endo<EndoI, T>
  static T endo(const T &x) {
    return EndoI::endo(x);
  }

  template <typename U> struct e;
  template <typename U> struct md;

  template <typename U> struct e {
    // TYPES
    struct Leaf {
      uint64_t n;
    };

    struct Tag {
      U u;
    };

    struct Add {
      std::shared_ptr<e<U>> a;
      std::shared_ptr<e<U>> b;
    };

    struct Meta {
      std::shared_ptr<md<U>> m;
    };

    using variant_t = std::variant<Leaf, Tag, Add, Meta>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(Leaf _v) : v_(std::move(_v)) {}

    explicit e(Tag _v) : v_(std::move(_v)) {}

    explicit e(Add _v) : v_(std::move(_v)) {}

    explicit e(Meta _v) : v_(std::move(_v)) {}

    template <typename CraneU>
    e(const e<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename e<CraneU>::Leaf>(_other.v())) {
              const auto &[n] = std::get<typename e<CraneU>::Leaf>(_other.v());
              return Leaf{n};
            } else if (
                    std::holds_alternative<typename e<CraneU>::Tag>(_other.v())) {
              const auto &[u] = std::get<typename e<CraneU>::Tag>(_other.v());
              return Tag{[&]() -> U {
                if constexpr (crane_convertible<U, const CraneU &>) {
                  return crane_convert<U>(u);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else if (
                    std::holds_alternative<typename e<CraneU>::Add>(_other.v())) {
              const auto &[a, b] =
                  std::get<typename e<CraneU>::Add>(_other.v());
              return Add{
                  a ? std::make_shared<e<U>>(crane_convert<e<U>>(*a)) : nullptr,
                  b ? std::make_shared<e<U>>(crane_convert<e<U>>(*b))
                    : nullptr};
            } else {
              const auto &[m] = std::get<typename e<CraneU>::Meta>(_other.v());
              return Meta{m ? std::make_shared<md<U>>(crane_convert<md<U>>(*m))
                            : nullptr};
            }
          }()) {}

    static e<U> leaf(uint64_t n) { return e<U>(Leaf{n}); }

    static e<U> tag(U u) { return e<U>(Tag{std::move(u)}); }

    static e<U> add(crane::shared_child_slot<e<U>> a,
                    crane::shared_child_slot<e<U>> b) {
      return e<U>(Add{a.take(), b.take()});
    }

    static e<U> meta(md<U> m) {
      return e<U>(Meta{std::make_shared<md<U>>(std::move(m))});
    }

    // MANIPULATORS
    ~e() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Add>(&_v)) {
          if (_alt->a && _alt->a.use_count() == 1) {
            _stack.push_back(std::move(_alt->a));
          }
          if (_alt->b && _alt->b.use_count() == 1) {
            _stack.push_back(std::move(_alt->b));
          }
        }
        if (auto *_alt = std::get_if<Meta>(&_v)) {
          if (_alt->m && _alt->m.use_count() == 1) {
            _stack.push_back(std::move(_alt->m));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<e<U>>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<md<U>>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<typename md<U>::MConst>(&_pv)) {
                if (_alt->x && _alt->x.use_count() == 1) {
                  _stack.push_back(std::move(_alt->x));
                }
              }
              if (auto *_alt = std::get_if<typename md<U>::MPair>(&_pv)) {
                if (_alt->a && _alt->a.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a));
                }
                if (_alt->b && _alt->b.use_count() == 1) {
                  _stack.push_back(std::move(_alt->b));
                }
              }
            }
          }
        }
      }
    }

    e(const e &) = default;
    e &operator=(const e &) = default;
    e(e &&) = default;
    e &operator=(e &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename U> struct md {
    // TYPES
    struct MNull {};

    struct MConst {
      U u;
      std::shared_ptr<e<U>> x;
    };

    struct MNode {
      std::shared_ptr<List<md<U>>> l;
    };

    struct MPair {
      std::shared_ptr<md<U>> a;
      std::shared_ptr<md<U>> b;
    };

    using variant_t = std::variant<MNull, MConst, MNode, MPair>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    md() {}

    explicit md(MNull _v) : v_(_v) {}

    explicit md(MConst _v) : v_(std::move(_v)) {}

    explicit md(MNode _v) : v_(std::move(_v)) {}

    explicit md(MPair _v) : v_(std::move(_v)) {}

    template <typename CraneU>
    md(const md<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename md<CraneU>::MNull>(_other.v())) {
              return MNull{};
            } else if (
                std::holds_alternative<typename md<CraneU>::MConst>(_other.v())) {
              const auto &[u, x] =
                  std::get<typename md<CraneU>::MConst>(_other.v());
              return MConst{
                  [&]() -> U {
                    if constexpr (crane_convertible<U, const CraneU &>) {
                      return crane_convert<U>(u);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  x ? std::make_shared<e<U>>(crane_convert<e<U>>(*x))
                    : nullptr};
            } else if (
                std::holds_alternative<typename md<CraneU>::MNode>(_other.v())) {
              const auto &[l] =
                  std::get<typename md<CraneU>::MNode>(_other.v());
              return MNode{l ? std::make_shared<List<md<U>>>(
                                   crane_convert<List<md<U>>>(*l))
                             : nullptr};
            } else {
              const auto &[a, b] =
                  std::get<typename md<CraneU>::MPair>(_other.v());
              return MPair{a ? std::make_shared<md<U>>(crane_convert<md<U>>(*a))
                             : nullptr,
                           b ? std::make_shared<md<U>>(crane_convert<md<U>>(*b))
                             : nullptr};
            }
          }()) {}

    static md<U> mnull() { return md<U>(MNull{}); }

    static md<U> mconst(U u, e<U> x) {
      return md<U>(MConst{std::move(u), std::make_shared<e<U>>(std::move(x))});
    }

    static md<U> mnode(List<md<U>> l) {
      return md<U>(MNode{std::make_shared<List<md<U>>>(std::move(l))});
    }

    static md<U> mpair(crane::shared_child_slot<md<U>> a,
                       crane::shared_child_slot<md<U>> b) {
      return md<U>(MPair{a.take(), b.take()});
    }

    // MANIPULATORS
    ~md() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<MConst>(&_v)) {
          if (_alt->x && _alt->x.use_count() == 1) {
            _stack.push_back(std::move(_alt->x));
          }
        }
        if (auto *_alt = std::get_if<MNode>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->l.get();
            while (std::holds_alternative<typename List<md<U>>::Cons>(_lp->v())) {
              auto &_lc = std::get<typename List<md<U>>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<md<U>>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->l.reset();
          }
        }
        if (auto *_alt = std::get_if<MPair>(&_v)) {
          if (_alt->a && _alt->a.use_count() == 1) {
            _stack.push_back(std::move(_alt->a));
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
        if (auto *_sp = crane::any_cast<std::shared_ptr<md<U>>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<e<U>>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<typename e<U>::Add>(&_pv)) {
                if (_alt->a && _alt->a.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a));
                }
                if (_alt->b && _alt->b.use_count() == 1) {
                  _stack.push_back(std::move(_alt->b));
                }
              }
              if (auto *_alt = std::get_if<typename e<U>::Meta>(&_pv)) {
                if (_alt->m && _alt->m.use_count() == 1) {
                  _stack.push_back(std::move(_alt->m));
                }
              }
            }
          }
        }
      }
    }

    md(const md &) = default;
    md &operator=(const md &) = default;
    md(md &&) = default;
    md &operator=(md &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename U, typename P, typename F0, typename F1, typename F2,
            typename F3>
    requires std::is_invocable_r_v<P, F0 &, const uint64_t &> &&
             std::is_invocable_r_v<P, F1 &, const U &>
  static P e_rect(F0 &&f, F1 &&f0, F2 &&f1, F3 &&f2, const e<U> &e0) {
    // Explicit stack for the non-tail recursion of e_rect.
    struct _call {
      const e<U> *e0;
    };

    struct _after_first_e_rect {
      std::shared_ptr<e<U>> a;
      const e<U> *b;
    };

    struct _after_second_e_rect {
      std::shared_ptr<e<U>> a;
      const e<U> *b;
      P e_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_e_rect, _after_second_e_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&e0});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [e0_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const e<U> &e0 = *e0_ptr;
        if (std::holds_alternative<typename e<U>::Leaf>(e0.v())) {
          const auto &[n] = std::get<typename e<U>::Leaf>(e0.v());
          _result = f(n);
        } else if (std::holds_alternative<typename e<U>::Tag>(e0.v())) {
          const auto &[u] = std::get<typename e<U>::Tag>(e0.v());
          _result = f0(u);
        } else if (std::holds_alternative<typename e<U>::Add>(e0.v())) {
          const auto &[a, b] = std::get<typename e<U>::Add>(e0.v());
          _stack.emplace_back(_after_first_e_rect{a, b.get()});
          _stack.emplace_back(_call{a.get()});
        } else {
          const auto &[m] = std::get<typename e<U>::Meta>(e0.v());
          _result = f2(*m);
        }
      } else if (std::holds_alternative<_after_first_e_rect>(_popped)) {
        auto [a, b_ptr] = std::move(std::get<_after_first_e_rect>(_popped));
        _stack.pop_back();
        const e<U> &b = *b_ptr;
        _stack.emplace_back(
            _after_second_e_rect{std::move(a), &b, std::move(_result)});
        _stack.emplace_back(_call{&b});
      } else {
        auto [a, b_ptr, e_rect_result] =
            std::move(std::get<_after_second_e_rect>(_popped));
        _stack.pop_back();
        const e<U> &b = *b_ptr;
        _result = f1(*a, std::move(e_rect_result), b, std::move(_result));
      }
    }
    return _result;
  }

  template <typename U, typename P, typename F0, typename F1, typename F2,
            typename F3>
  static P e_rec(F0 &&f, F1 &&f0, F2 &&f1, F3 &&f2, const e<U> &e0) {
    return e_rect<U, P>(f, f0, f1, f2, e0);
  }

  template <typename U, typename P, typename F1, typename F2, typename F3>
  static P md_rect(P f, F1 &&f0, F2 &&f1, F3 &&f2, const md<U> &m) {
    // Explicit stack for the non-tail recursion of md_rect.
    struct _call {
      const md<U> *m;
    };

    struct _after_first_md_rect {
      std::shared_ptr<md<U>> a;
      const md<U> *b;
    };

    struct _after_second_md_rect {
      std::shared_ptr<md<U>> a;
      const md<U> *b;
      P md_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_md_rect, _after_second_md_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const md<U> &m = *m_ptr;
        if (std::holds_alternative<typename md<U>::MNull>(m.v())) {
          _result = f;
        } else if (std::holds_alternative<typename md<U>::MConst>(m.v())) {
          const auto &[u, x] = std::get<typename md<U>::MConst>(m.v());
          _result = f0(u, *x);
        } else if (std::holds_alternative<typename md<U>::MNode>(m.v())) {
          const auto &[l] = std::get<typename md<U>::MNode>(m.v());
          _result = f1(*l);
        } else {
          const auto &[a, b] = std::get<typename md<U>::MPair>(m.v());
          _stack.emplace_back(_after_first_md_rect{a, b.get()});
          _stack.emplace_back(_call{a.get()});
        }
      } else if (std::holds_alternative<_after_first_md_rect>(_popped)) {
        auto [a, b_ptr] = std::move(std::get<_after_first_md_rect>(_popped));
        _stack.pop_back();
        const md<U> &b = *b_ptr;
        _stack.emplace_back(
            _after_second_md_rect{std::move(a), &b, std::move(_result)});
        _stack.emplace_back(_call{&b});
      } else {
        auto [a, b_ptr, md_rect_result] =
            std::move(std::get<_after_second_md_rect>(_popped));
        _stack.pop_back();
        const md<U> &b = *b_ptr;
        _result = f2(*a, std::move(md_rect_result), b, std::move(_result));
      }
    }
    return _result;
  }

  template <typename U, typename P, typename F1, typename F2, typename F3>
  static P md_rec(P f, F1 &&f0, F2 &&f1, F3 &&f2, const md<U> &m) {
    return md_rect<U, P>(std::move(f), f0, f1, f2, m);
  }

  template <typename EndoI, typename U, typename V, typename F0>
    requires Endo<EndoI, uint64_t> &&
             std::is_invocable_r_v<V, F0 &, const U &> &&
             std::is_invocable_r_v<V, F0 &, U &>
  static e<V> ft_e(F0 &&f, const e<U> &x) {
    // Explicit stack for the non-tail recursion of ft_e.
    struct _call {
      const e<U> *x;
    };

    struct _after_first_ft_e {
      const e<U> *b;
    };

    struct _after_second_ft_e {
      e<V> ft_e_result;
    };

    struct _after_ft_e {
      U u;
    };

    using _frame =
        std::variant<_call, _after_first_ft_e, _after_second_ft_e, _after_ft_e>;
    e<V> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&x});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [x_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const e<U> &x = *x_ptr;
        if (std::holds_alternative<typename e<U>::Leaf>(x.v())) {
          const auto &[n] = std::get<typename e<U>::Leaf>(x.v());
          _result = e<V>::leaf(EndoI::endo(n));
        } else if (std::holds_alternative<typename e<U>::Tag>(x.v())) {
          const auto &[u] = std::get<typename e<U>::Tag>(x.v());
          _result = e<V>::tag(f(u));
        } else if (std::holds_alternative<typename e<U>::Add>(x.v())) {
          const auto &[a, b] = std::get<typename e<U>::Add>(x.v());
          _stack.emplace_back(_after_first_ft_e{b.get()});
          _stack.emplace_back(_call{a.get()});
        } else {
          const auto &[m] = std::get<typename e<U>::Meta>(x.v());
          const md<U> &m_value = *m;
          if (std::holds_alternative<typename md<U>::MNull>(m_value.v())) {
            _result = e<V>::meta(md<V>::mnull());
          } else if (
                  std::holds_alternative<typename md<U>::MConst>(m_value.v())) {
            const auto &[u, x0] = std::get<typename md<U>::MConst>(m_value.v());
            _stack.emplace_back(_after_ft_e{u});
            _stack.emplace_back(_call{x0.get()});
          } else if (std::holds_alternative<typename md<U>::MNode>(m_value.v())) {
            const auto &[l] = std::get<typename md<U>::MNode>(m_value.v());
            const List<md<U>> &l_value = *l;
            _result = e<V>::meta(md<V>::mnode(l_value.template map<md<V>>(
                [=](md<U> _x0) -> md<V> {
                  return ft_md<EndoI, U, V>(f, _x0);
                })));
          } else {
            const auto &[a, b] = std::get<typename md<U>::MPair>(m_value.v());
            _result = e<V>::meta(md<V>::mpair(ft_md<EndoI, U, V>(f, *a),
                                              ft_md<EndoI, U, V>(f, *b)));
          }
        }
      } else if (std::holds_alternative<_after_first_ft_e>(_popped)) {
        auto [b_ptr] = std::move(std::get<_after_first_ft_e>(_popped));
        _stack.pop_back();
        const e<U> &b = *b_ptr;
        _stack.emplace_back(_after_second_ft_e{std::move(_result)});
        _stack.emplace_back(_call{&b});
      } else if (std::holds_alternative<_after_second_ft_e>(_popped)) {
        auto [ft_e_result] = std::move(std::get<_after_second_ft_e>(_popped));
        _stack.pop_back();
        _result = e<V>::add(std::move(ft_e_result), std::move(_result));
      } else {
        auto [u] = std::move(std::get<_after_ft_e>(_popped));
        _stack.pop_back();
        _result = e<V>::meta(md<V>::mconst(f(u), std::move(_result)));
      }
    }
    return _result;
  }

  template <typename EndoI, typename U, typename V, typename F0>
    requires Endo<EndoI, uint64_t> &&
             std::is_invocable_r_v<V, F0 &, const U &> &&
             std::is_invocable_r_v<V, F0 &, U &>
  static md<V> ft_md(F0 &&f, const md<U> &m) {
    // Explicit stack for the non-tail recursion of ft_md.
    struct _call {
      const md<U> *m;
    };

    struct _after_ft_md {
      U u;
    };

    struct _after_first_ft_md {
      const md<U> *b;
    };

    struct _after_second_ft_md {
      md<V> ft_md_result;
    };

    using _frame = std::variant<_call, _after_ft_md, _after_first_ft_md,
                                _after_second_ft_md>;
    md<V> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&m});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [m_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const md<U> &m = *m_ptr;
        if (std::holds_alternative<typename md<U>::MNull>(m.v())) {
          _result = md<V>::mnull();
        } else if (std::holds_alternative<typename md<U>::MConst>(m.v())) {
          const auto &[u, x] = std::get<typename md<U>::MConst>(m.v());
          auto &&_sv0 = *x;
          if (std::holds_alternative<typename e<U>::Leaf>(_sv0.v())) {
            const auto &[n] = std::get<typename e<U>::Leaf>(_sv0.v());
            _result = md<V>::mconst(f(u), e<V>::leaf(EndoI::endo(n)));
          } else if (std::holds_alternative<typename e<U>::Tag>(_sv0.v())) {
            const auto &[u0] = std::get<typename e<U>::Tag>(_sv0.v());
            _result = md<V>::mconst(f(u), e<V>::tag(f(u0)));
          } else if (std::holds_alternative<typename e<U>::Add>(_sv0.v())) {
            const auto &[a, b] = std::get<typename e<U>::Add>(_sv0.v());
            _result = md<V>::mconst(f(u), e<V>::add(ft_e<EndoI, U, V>(f, *a),
                                                    ft_e<EndoI, U, V>(f, *b)));
          } else {
            const auto &[m0] = std::get<typename e<U>::Meta>(_sv0.v());
            _stack.emplace_back(_after_ft_md{u});
            _stack.emplace_back(_call{m0.get()});
          }
        } else if (std::holds_alternative<typename md<U>::MNode>(m.v())) {
          const auto &[l] = std::get<typename md<U>::MNode>(m.v());
          const List<md<U>> &l_value = *l;
          _result = md<V>::mnode(l_value.template map<md<V>>(
              [=](md<U> _x0) -> md<V> { return ft_md<EndoI, U, V>(f, _x0); }));
        } else {
          const auto &[a, b] = std::get<typename md<U>::MPair>(m.v());
          _stack.emplace_back(_after_first_ft_md{b.get()});
          _stack.emplace_back(_call{a.get()});
        }
      } else if (std::holds_alternative<_after_ft_md>(_popped)) {
        auto [u] = std::move(std::get<_after_ft_md>(_popped));
        _stack.pop_back();
        _result = md<V>::mconst(f(u), e<V>::meta(std::move(_result)));
      } else if (std::holds_alternative<_after_first_ft_md>(_popped)) {
        auto [b_ptr] = std::move(std::get<_after_first_ft_md>(_popped));
        _stack.pop_back();
        const md<U> &b = *b_ptr;
        _stack.emplace_back(_after_second_ft_md{std::move(_result)});
        _stack.emplace_back(_call{&b});
      } else {
        auto [ft_md_result] = std::move(std::get<_after_second_ft_md>(_popped));
        _stack.pop_back();
        _result = md<V>::mpair(std::move(ft_md_result), std::move(_result));
      }
    }
    return _result;
  }

  static uint64_t sum_e(const e<uint64_t> &x);
  static uint64_t sum_md(const md<uint64_t> &m);

  struct endo_double {
    constexpr static uint64_t endo(uint64_t n) { return 2 * n; }
  };

  static_assert(Endo<endo_double, uint64_t>);
  [[gnu::used]] static inline const e<uint64_t> sample = e<uint64_t>::add(
      e<uint64_t>::leaf(UINT64_C(1)),
      e<uint64_t>::meta(md<uint64_t>::mpair(
          md<uint64_t>::mconst(UINT64_C(5),
                               e<uint64_t>::add(e<uint64_t>::leaf(UINT64_C(2)),
                                                e<uint64_t>::tag(UINT64_C(7)))),
          md<uint64_t>::mnode(List<md<uint64_t>>::cons(
              md<uint64_t>::mnull(),
              List<md<uint64_t>>::cons(
                  md<uint64_t>::mconst(UINT64_C(1),
                                       e<uint64_t>::leaf(UINT64_C(4))),
                  List<md<uint64_t>>::nil()))))));
  /// leaves doubled: 2*(1+2+4) = 14; tags and consts +100 each: 107 + 105 + 101
  /// = 313
  static bool check();
};
