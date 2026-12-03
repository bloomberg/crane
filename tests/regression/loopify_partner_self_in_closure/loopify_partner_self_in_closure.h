#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <initializer_list>
#include <memory>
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
};

/// `sum_e` calls its partner `sum_md` as an operand, and `sum_md` calls `sum_e`
/// back, so `sum_e`'s machine would enter a copy of `sum_md` -- but `sum_md`
/// also calls itself inside the closure it folds a list with, and the copy a
/// machine enters is no value a closure could call. Its body runs in place of
/// the call instead.
struct LoopifyPartnerSelfInClosure {
  struct e;
  struct md;

  struct e {
    // TYPES
    struct Leaf {
      uint64_t n;
    };

    struct Meta {
      std::shared_ptr<md> m;
    };

    using variant_t = std::variant<Leaf, Meta>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    e() {}

    explicit e(Leaf _v) : v_(std::move(_v)) {}

    explicit e(Meta _v) : v_(std::move(_v)) {}

    static e leaf(uint64_t n) { return e(Leaf{n}); }

    static e meta(md m) { return e(Meta{std::make_shared<md>(std::move(m))}); }

    // MANIPULATORS
    ~e() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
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
        if (auto *_sp = crane::any_cast<std::shared_ptr<e>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<md>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<md::MConst>(&_pv)) {
                if (_alt->x && _alt->x.use_count() == 1) {
                  _stack.push_back(std::move(_alt->x));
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

  struct md {
    // TYPES
    struct MNil {};

    struct MNode {
      std::shared_ptr<List<md>> l;
    };

    struct MConst {
      std::shared_ptr<e> x;
    };

    using variant_t = std::variant<MNil, MNode, MConst>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    md() {}

    explicit md(MNil _v) : v_(_v) {}

    explicit md(MNode _v) : v_(std::move(_v)) {}

    explicit md(MConst _v) : v_(std::move(_v)) {}

    static md mnil() { return md(MNil{}); }

    static md mnode(List<md> l) {
      return md(MNode{std::make_shared<List<md>>(std::move(l))});
    }

    static md mconst(e x) {
      return md(MConst{std::make_shared<e>(std::move(x))});
    }

    // MANIPULATORS
    ~md() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<MNode>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->l.get();
            while (std::holds_alternative<List<md>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<md>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<md>(std::move(_lc.a)));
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
        if (auto *_alt = std::get_if<MConst>(&_v)) {
          if (_alt->x && _alt->x.use_count() == 1) {
            _stack.push_back(std::move(_alt->x));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<md>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<e>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<e::Meta>(&_pv)) {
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

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P e_rect(F &&leaf, G &&meta, const e &e0) {
    if (std::holds_alternative<e::Leaf>(e0.v())) {
      const auto &[n] = std::get<e::Leaf>(e0.v());
      return leaf(n);
    } else {
      const auto &[m] = std::get<e::Meta>(e0.v());
      return meta(*m);
    }
  }

  template <typename P, typename F, typename G>
  static P e_rec(F &&leaf, G &&meta, const e &e0) {
    return e_rect<P>(leaf, meta, e0);
  }

  template <typename P, typename F, typename G>
  static P md_rect(P mNil, F &&mNode, G &&mConst, const md &m) {
    if (std::holds_alternative<md::MNil>(m.v())) {
      return mNil;
    } else if (std::holds_alternative<md::MNode>(m.v())) {
      const auto &[l] = std::get<md::MNode>(m.v());
      return mNode(*l);
    } else {
      const auto &[x] = std::get<md::MConst>(m.v());
      return mConst(*x);
    }
  }

  template <typename P, typename F, typename G>
  static P md_rec(P mNil, F &&mNode, G &&mConst, const md &m) {
    return md_rect<P>(std::move(mNil), mNode, mConst, m);
  }

  static uint64_t sum_e(const e &x);
  static uint64_t sum_md(const md &m);
  /// 1 + (2 + (1 + 3)).
  static bool check();
};
