#pragma once
/// @file
/// From qedb, with `Set Crane Loopify`: `walk_tag` splices `walk`'s body in as
/// the value `let (w, s3)` destructures, and Normalize copied that
/// destructuring into each branch of the spliced match. It went in after the
/// branch's lets but not through its one-branch matches, so in the `Wrap`
/// branch the whole
/// `let (x0, s3) := walk_tag g s2 in let (y, s4) := walk_tag g s3 in (x0 + y, s4)`
/// became the value of a temporary. The temporary was declared before the first
/// call's frame and assigned after the second, and its value's binders shared
/// the block of `w` and `s3`: the C++ read an undeclared `_tmp9` and declared
/// `s4` twice. The copy now goes through one-branch matches as through lets,
/// after the last call, and `walk (Wrap (Tag (Leaf 1) (Leaf 2))) 0` is
/// `(10, 8)`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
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
};

struct LoopifyMutualPairRedeclare {
  struct tree;
  struct tag;

  struct tree {
    // TYPES
    struct Leaf {
      uint64_t a0;
    };

    struct Node {
      std::shared_ptr<List<tree>> a0;
    };

    struct Wrap {
      std::shared_ptr<tag> a0;
    };

    using variant_t = std::variant<Leaf, Node, Wrap>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(std::move(_v)) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    explicit tree(Wrap _v) : v_(std::move(_v)) {}

    static tree leaf(uint64_t a0) { return tree(Leaf{a0}); }

    static tree node(List<tree> a0) {
      return tree(Node{std::make_shared<List<tree>>(std::move(a0))});
    }

    static tree wrap(tag a0) {
      return tree(Wrap{std::make_shared<tag>(std::move(a0))});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a0.get();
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
            _alt->a0.reset();
          }
        }
        if (auto *_alt = std::get_if<Wrap>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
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
          if (auto *_sp = crane::any_cast<std::shared_ptr<tag>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<tag::Tag0>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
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

  struct tag {
    // TYPES
    struct Tag0 {
      std::shared_ptr<tree> a0;
      std::shared_ptr<tree> a1;
    };

    using variant_t = std::variant<Tag0>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tag() {}

    explicit tag(Tag0 _v) : v_(std::move(_v)) {}

    static tag tag0(tree a0, tree a1) {
      return tag(Tag0{std::make_shared<tree>(std::move(a0)),
                      std::make_shared<tree>(std::move(a1))});
    }

    // MANIPULATORS
    ~tag() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Tag0>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<tag>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<tree>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<tree::Wrap>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
              }
            }
          }
        }
      }
    }

    tag(const tag &) = default;
    tag &operator=(const tag &) = default;
    tag(tag &&) = default;
    tag &operator=(tag &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G, typename H>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P tree_rect(F &&leaf, G &&node, H &&wrap, const tree &t) {
    if (std::holds_alternative<tree::Leaf>(t.v())) {
      const auto &[n] = std::get<tree::Leaf>(t.v());
      return leaf(n);
    } else if (std::holds_alternative<tree::Node>(t.v())) {
      const auto &[l] = std::get<tree::Node>(t.v());
      return node(*l);
    } else {
      const auto &[t0] = std::get<tree::Wrap>(t.v());
      return wrap(*t0);
    }
  }

  template <typename P, typename F, typename G, typename H>
  static P tree_rec(F &&leaf, G &&node, H &&wrap, const tree &t) {
    return tree_rect<P>(leaf, node, wrap, t);
  }

  template <typename P, typename F> static P tag_rect(F &&tag0, const tag &t) {
    const auto &[t0, t1] = std::get<tag::Tag0>(t.v());
    return tag0(*t0, *t1);
  }

  template <typename P, typename F> static P tag_rec(F &&tag0, const tag &t) {
    return tag_rect<P>(tag0, t);
  }

  template <typename A, typename B, typename F>
  static std::pair<List<B>, uint64_t> map_st(F &&f, const List<A> &l,
                                             uint64_t s) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      uint64_t s;
      const List<A> *l;
    };

    struct _after_map_st {
      B y;
    };

    using _frame = std::variant<_call, _after_map_st>;
    std::pair<List<B>, uint64_t> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{s, &l});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        const List<A> &l = *std::get<_call>(_popped).l;
        auto [s, _] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
          _result = std::make_pair(List<B>::nil(), s);
        } else {
          const auto &[x, xs] = std::get<typename List<A>::Cons>(l.v());
          auto [y, s1] = f(x, s);
          _stack.emplace_back(_after_map_st{std::move(y)});
          _stack.emplace_back(_call{s1, xs.get()});
        }
      } else {
        auto [y] = std::move(std::get<_after_map_st>(_popped));
        _stack.pop_back();
        auto [ys, s2] = std::move(_result);
        _result =
            std::make_pair(List<B>::cons(std::move(y), std::move(ys)), s2);
      }
    }
    return _result;
  }

  static std::pair<uint64_t, uint64_t> walk(const tree &t, uint64_t s);
  static std::pair<uint64_t, uint64_t> walk_tag(const tag &g, uint64_t s);
};
