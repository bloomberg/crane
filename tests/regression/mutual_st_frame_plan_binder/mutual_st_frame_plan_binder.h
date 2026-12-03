#pragma once
/// @file

#include "crane_fn.h"
#include "lazy.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <initializer_list>
#include <memory>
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, A &, T1 &&>
  T1 fold_right(F &&f, T1 a0) const {
    const List<A> *_self = this;

    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right {
      A b;
    };

    using _frame = std::variant<_call, _after_fold_right>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [_self] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        if (std::holds_alternative<Nil>(_self->v())) {
          _result = a0;
        } else {
          const auto &[b, l0] = std::get<Cons>(_self->v());
          _stack.emplace_back(_after_fold_right{b});
          _stack.emplace_back(_call{l0.get()});
        }
      } else {
        auto [b] = std::move(std::get<_after_fold_right>(_popped));
        _stack.pop_back();
        _result = f(b, std::move(_result));
      }
    }
    return _result;
  }
};

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: generated program, shrunk by ephyra and delta-reduced
/// (unrelated-looking declarations kept are needed for the trigger).
///
/// A mutual fixpoint returning `st (ptree nat)` through a local fixpoint seeded
/// with the recursive call, next to a fold with nested non-tail local
/// fixpoints: CRANE_CHECK_IR=1 reports "frame plan: a binder the recursion plan
/// finds live across a call has no local in scope standing for it".

template <typename I, typename A>
concept Sz = requires {
  { I::sz(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};
template <typename I, typename A>
concept Mon = requires {
  { I::munit() } -> std::convertible_to<A>;
  { I::mop(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<A>;
};

struct MutualStFramePlanBinder {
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
        std::shared_ptr<tree> t0;
        uint64_t n;
        const tree *t1;
      };

      struct _after_second_tree_rect {
        std::shared_ptr<tree> t0;
        uint64_t n;
        const tree *t1;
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
            const auto &[t0, n, t1] = std::get<Node>(_self->v());
            _stack.emplace_back(_after_first_tree_rect{t0, n, t1.get()});
            _stack.emplace_back(_call{t0.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [t0, n, t1_ptr] =
              std::move(std::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t1 = *t1_ptr;
          _stack.emplace_back(_after_second_tree_rect{std::move(t0), n, &t1,
                                                      std::move(_result)});
          _stack.emplace_back(_call{t1_ptr});
        } else {
          const tree &t1 = *std::get<_after_second_tree_rect>(_popped).t1;
          auto [t0, n, _, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          _result =
              node(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct pt {
    uint64_t px;
    bool py;
  };

  template <typename A> struct ptree {
    // TYPES
    struct PLeaf {};

    struct PNode {
      std::shared_ptr<ptree<A>> a0;
      A a1;
      std::shared_ptr<ptree<A>> a2;
    };

    using variant_t = std::variant<PLeaf, PNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    ptree() {}

    explicit ptree(PLeaf _v) : v_(_v) {}

    explicit ptree(PNode _v) : v_(std::move(_v)) {}

    static ptree<A> pleaf() { return ptree<A>(PLeaf{}); }

    static ptree<A> pnode(crane::shared_child_slot<ptree<A>> a0, A a1,
                          crane::shared_child_slot<ptree<A>> a2) {
      return ptree<A>(PNode{a0.take(), std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~ptree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<PLeaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<PNode>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<ptree<A>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<PNode>(&_v)) {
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

    ptree(const ptree &) = default;
    ptree &operator=(const ptree &) = default;
    ptree(ptree &&) = default;
    ptree &operator=(ptree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }

    template <typename T1, typename F> T1 ptree_rec(T1 pLeaf, F &&pNode) const {
      return this->template ptree_rect<T1>(std::move(pLeaf), pNode);
    }

    template <typename T1, typename F>
    T1 ptree_rect(T1 pLeaf, F &&pNode) const {
      const ptree<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A a;
        const ptree<A> *p1;
      };

      struct _after_second_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A a;
        const ptree<A> *p1;
        T1 ptree_rect_result;
      };

      using _frame = std::variant<_call, _after_first_ptree_rect,
                                  _after_second_ptree_rect>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<PLeaf>(_self->v())) {
            _result = pLeaf;
          } else {
            const auto &[p0, a, p1] = std::get<PNode>(_self->v());
            _stack.emplace_back(_after_first_ptree_rect{p0, a, p1.get()});
            _stack.emplace_back(_call{p0.get()});
          }
        } else if (std::holds_alternative<_after_first_ptree_rect>(_popped)) {
          auto [p0, a, p1_ptr] =
              std::move(std::get<_after_first_ptree_rect>(_popped));
          _stack.pop_back();
          const ptree<A> &p1 = *p1_ptr;
          _stack.emplace_back(_after_second_ptree_rect{
              std::move(p0), std::move(a), &p1, std::move(_result)});
          _stack.emplace_back(_call{p1_ptr});
        } else {
          const ptree<A> &p1 = *std::get<_after_second_ptree_rect>(_popped).p1;
          auto [p0, a, _, ptree_rect_result] =
              std::move(std::get<_after_second_ptree_rect>(_popped));
          _stack.pop_back();
          _result = pNode(*p0, std::move(ptree_rect_result), a, p1,
                          std::move(_result));
        }
      }
      return _result;
    }
  };

  struct stream {
    // TYPES
    template <typename S0 = stream> struct SCons_ {
      uint64_t a0;
      S0 a1;
    };

    using SCons = SCons_<>;
    using variant_t = std::variant<SCons>;

  private:
    // DATA
    crane::lazy<variant_t> lazy_v_;

  public:
    // CREATORS
    stream() {}

    explicit stream(SCons _v)
        : lazy_v_(crane::lazy<variant_t>(variant_t(std::move(_v)))) {}

    explicit stream(crane::fn<variant_t()> _thunk)
        : lazy_v_(crane::lazy<variant_t>(std::move(_thunk))) {}

    static stream scons(uint64_t a0, stream a1) {
      return stream(crane::lazy<variant_t>(
          std::in_place, std::in_place_index<0>, a0, std::move(a1)));
    }

    explicit stream(crane::lazy<variant_t> _cell) : lazy_v_(std::move(_cell)) {}

    template <typename F> static stream lazy_(F &&thunk) {
      return stream(crane::lazy<variant_t>::delegate(std::forward<F>(thunk)));
    }

    // ACCESSORS
    const variant_t &v() const { return lazy_v_.force(); }

    const crane::lazy<variant_t> &lazy_cell() const { return lazy_v_; }
  };

  struct mon_nat {
    static constexpr uint64_t munit() { return 0; }

    static constexpr uint64_t mop(uint64_t n, uint64_t m) { return n + m; }
  };

  static_assert(Mon<mon_nat, uint64_t>);

  template <typename MonI, typename A>
    requires Mon<MonI, A>
  static A mconcat(const List<A> &l) {
    return l.template fold_right<A>(MonI::mop, MonI::munit());
  }

  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename A> static st<A> sret(A a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  static st<ptree<uint64_t>> h4a(const List<tree> &n50);
  static uint64_t h4b(const List<tree> &n76);
};
