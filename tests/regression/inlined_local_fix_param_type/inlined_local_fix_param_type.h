#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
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

  /// flat_map
  ///
  /// @tparam F0 callable for parameter @p f0
  template <typename T1, typename F0>
    requires std::is_invocable_r_v<List<T1>, F0 &, A &>
  List<T1> flat_map(F0 &&f0) const {
    const List<A> *_self = this;

    // Explicit stack for the non-tail recursion of flat_map.
    struct _call {
      const List<A> *_self;
    };

    struct _after_flat_map {
      A x;
    };

    using _frame = std::variant<_call, _after_flat_map>;
    List<T1> _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = List<T1>::nil();
        } else {
          const auto &[x, l0] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_flat_map{x});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [x] = std::move(std::get<_after_flat_map>(_popped));
        _stack.pop_back();
        _result = f0(x).app(std::move(_result));
      }
    }
    return _result;
  }

  uint64_t length() const {
    // Loop replaces the recursion; _pending counts the calls still to finish.
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = std::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }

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

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: a generated program, shrunk by ephyra and reduced by hand.
///
/// A local fixpoint called once with a literal list of pairs, inside a
/// polymorphic definition, is inlined; its list parameter is declared
/// `List<T1>` although the literal is `List<std::pair<uint64_t, T1>>`. The
/// converting constructor compiles, and at run time throws
/// `std::logic_error: unreachable: inactive constructor field at this instantiation`
/// (wrong type, caught only by that guard).
struct InlinedLocalFixParamType {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree> a0;
      uint64_t a1;
      std::shared_ptr<tree> a2;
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

    static tree node(crane::shared_child_slot<tree> a0, uint64_t a1,
                     crane::shared_child_slot<tree> a2) {
      return tree(Node{a0.take(), a1, a2.take()});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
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

    tree(const tree &) = default;
    tree &operator=(const tree &) = default;
    tree(tree &&) = default;
    tree &operator=(tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F1>
  static P tree_rect(P f0, F1 &&f1, const tree &t0) {
    if (std::holds_alternative<tree::Leaf>(t0.v())) {
      return f0;
    } else {
      const auto &[t1, n, t2] = std::get<tree::Node>(t0.v());
      return f1(*t1, tree_rect<P>(f0, f1, *t1), n, *t2,
                tree_rect<P>(f0, f1, *t2));
    }
  }

  template <typename P, typename F1>
  static P tree_rec(P f0, F1 &&f1, const tree &t0) {
    return tree_rect<P>(std::move(f0), f1, t0);
  }

  template <typename A> static List<std::optional<tree>> f(const A &a) {
    const List<tree> &l0 = [&]() {
      List<std::pair<uint64_t, A>> l = List<std::pair<uint64_t, A>>::cons(
          std::make_pair(UINT64_C(0), a), List<std::pair<uint64_t, A>>::nil());
      List<tree> acc = List<tree>::nil();
      if (std::holds_alternative<typename List<std::pair<uint64_t, A>>::Nil>(
              l.v_mut())) {
        return acc;
      } else {
        return List<bool>::cons(true, List<bool>::nil()).template flat_map<tree>(
            [](bool) { return List<tree>::nil(); });
      }
    }();
    const List<std::optional<tree>> &_x = List<std::optional<tree>>::nil();
    // Tail recursion as a loop.
    const List<tree> *cur_l = &l0;
    while (true) {
      if (std::holds_alternative<List<tree>::Nil>(cur_l->v())) {
        return List<std::optional<tree>>::nil();
      } else {
        const auto &[_, r] = std::get<List<tree>::Cons>(cur_l->v());
        cur_l = r.get();
      }
    }
  }

  static inline const uint64_t t = f<uint64_t>(UINT64_C(0)).length();

  /// The same defect with the list literal's elements themselves lists: `go`'s
  /// parameter was declared `List<T1>` for a `List<List<T1>>`.
  template <typename A> static uint64_t g(const A &) {
    auto go_impl = [](auto &_self_go, const List<List<A>> &l) -> uint64_t {
      if (std::holds_alternative<typename List<List<A>>::Nil>(l.v())) {
        return 0;
      } else {
        const auto &[_, r] = std::get<typename List<List<A>>::Cons>(l.v());
        return _self_go(_self_go, *r) + 1;
      }
    };
    const List<List<A>> &l0 = List<List<A>>::cons(
        List<A>::nil(),
        List<List<A>>::cons(List<A>::nil(), List<List<A>>::nil()));
    return go_impl(go_impl, l0);
  }

  static inline const uint64_t u = g<bool>(true);

  /// The same defect with a record accumulator, the list's elements pairs with
  /// the record, under a projection.
  struct pt {
    uint64_t px;
    bool py;
  };

  template <typename A> static bool h(const A &a) {
    return [&]() {
      auto go = [](const List<std::pair<A, pt>> &l, pt acc) -> pt {
        // Tail recursion as a loop.
        pt cur_acc = std::move(acc);
        const List<std::pair<A, pt>> *cur_l = &l;
        while (true) {
          if (std::holds_alternative<typename List<std::pair<A, pt>>::Nil>(
                  cur_l->v())) {
            return cur_acc;
          } else {
            const auto &[_, r] =
                std::get<typename List<std::pair<A, pt>>::Cons>(cur_l->v());
            cur_acc = pt{UINT64_C(0), true};
            cur_l = r.get();
          }
        }
      };
      return go(
          List<std::pair<A, pt>>::cons(std::make_pair(a, pt{UINT64_C(0), true}),
                                       List<std::pair<A, pt>>::nil()),
          pt{UINT64_C(0), false});
    }().py;
  }

  static inline const bool v = h<uint64_t>(UINT64_C(9));
};
