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

  template <typename T1> List<T1> concat() const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_concat {
      List<T1> x;
    };

    using _frame = std::variant<_call, _after_concat>;
    List<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<typename List<List<T1>>::Nil>(_self->v())) {
          _result = List<T1>::nil();
        } else {
          const auto &[x, l0] =
              std::get<typename List<List<T1>>::Cons>(_self->v());
          _stack.emplace_back(_after_concat{x});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_concat>(_popped));
        _stack.pop_back();
        _result = x.app(std::move(_result));
      }
    }
    return _result;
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

struct SectionMutualFix {
  struct env {
    List<uint64_t> names;
    List<uint64_t> more;
  };

  struct tree;
  struct forest;

  struct tree {
    // TYPES
    struct Leaf {
      uint64_t n;
    };

    struct Node {
      std::shared_ptr<List<tree>> fs;
      std::shared_ptr<forest> f;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(std::move(_v)) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf(uint64_t n) { return tree(Leaf{n}); }

    static tree node(List<tree> fs, forest f) {
      return tree(Node{std::make_shared<List<tree>>(std::move(fs)),
                       std::make_shared<forest>(std::move(f))});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->fs && _alt->fs.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->fs.get();
            while (std::holds_alternative<List<tree>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<tree>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<tree>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
              } else {
                break;
              }
            }
            _alt->fs.reset();
          }
          if (_alt->f && _alt->f.use_count() == 1) {
            _stack.push_back(std::move(_alt->f));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<tree>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<forest>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<forest::FCons>(&_pv)) {
                if (_alt->t && _alt->t.use_count() == 1) {
                  _stack.push_back(std::move(_alt->t));
                }
                if (_alt->f && _alt->f.use_count() == 1) {
                  _stack.push_back(std::move(_alt->f));
                }
              }
            }
          }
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
  };

  struct forest {
    // TYPES
    struct FNil {};

    struct FCons {
      std::shared_ptr<tree> t;
      std::shared_ptr<forest> f;
    };

    using variant_t = std::variant<FNil, FCons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    forest() {}

    explicit forest(FNil _v) : v_(_v) {}

    explicit forest(FCons _v) : v_(std::move(_v)) {}

    static forest fnil() { return forest(FNil{}); }

    static forest fcons(tree t, crane::shared_child_slot<forest> f) {
      return forest(FCons{std::make_shared<tree>(std::move(t)), f.take()});
    }

    // MANIPULATORS
    ~forest() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<FCons>(&_v)) {
          if (_alt->t && _alt->t.use_count() == 1) {
            _stack.push_back(std::move(_alt->t));
          }
          if (_alt->f && _alt->f.use_count() == 1) {
            _stack.push_back(std::move(_alt->f));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<forest>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<tree>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<tree::Node>(&_pv)) {
                if (_alt->f && _alt->f.use_count() == 1) {
                  _stack.push_back(std::move(_alt->f));
                }
              }
            }
          }
        }
      }
    }

    forest(const forest &) = default;
    forest &operator=(const forest &) = default;
    forest(forest &&) = default;
    forest &operator=(forest &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P tree_rect(F &&leaf0, G &&node0, const tree &t) {
    if (std::holds_alternative<tree::Leaf>(t.v())) {
      const auto &[n] = std::get<tree::Leaf>(t.v());
      return leaf0(n);
    } else {
      const auto &[fs, f] = std::get<tree::Node>(t.v());
      return node0(*fs, *f);
    }
  }

  template <typename P, typename F, typename G>
  static P tree_rec(F &&leaf0, G &&node0, const tree &t) {
    return tree_rect<P>(leaf0, node0, t);
  }

  template <typename P, typename F>
  static P forest_rect(P fNil, F &&fCons, const forest &f) {
    if (std::holds_alternative<forest::FNil>(f.v())) {
      return fNil;
    }
    const auto &[t, f0] = std::get<forest::FCons>(f.v());
    return fCons(*t, *f0, forest_rect<P>(std::move(fNil), fCons, *f0));
  }

  template <typename P, typename F>
  static P forest_rec(P fNil, F &&fCons, const forest &f) {
    return forest_rect<P>(std::move(fNil), fCons, f);
  }

  static List<uint64_t> tree_sum(const env &e, bool x, const List<uint64_t> &x0,
                                 const tree &x1);
  static List<uint64_t> forest_sum(const env &e, const List<uint64_t> &x,
                                   const forest &x0);
  static List<uint64_t> go(const env &e, const tree &t);
  static inline const env sample = env{
      List<uint64_t>::cons(1, List<uint64_t>::cons(2, List<uint64_t>::nil())),
      List<uint64_t>::cons(3, List<uint64_t>::cons(4, List<uint64_t>::nil()))};
  static inline const List<uint64_t> leaf = go(sample, tree::leaf(0));
  static inline const List<uint64_t> node =
      go(sample, tree::node(List<tree>::cons(tree::leaf(0), List<tree>::nil()),
                            forest::fcons(tree::leaf(0), forest::fnil())));
};
