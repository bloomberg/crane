#pragma once
/// @file
/// Crane bug (Ephyra round 33, FZ_RANK2, pre-existing, not minimised):
/// Expected: runs and prints what vm_compute gives. Actual: aborts with an
/// uncaught std::bad_any_cast: a box read at a shape it was not stored in.

#include "crane_fn.h"
#include "lazy.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <stdexcept>
#include <string>
#include <string_view>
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

/// `positive` is a datatype representing the strictly positive integers in a
/// binary way. Starting from 1 (represented by `xH`), one can add a new least
/// significant digit via `xO` (digit 0) or `xI` (digit 1). Numbers in
/// `positive` will also be denoted using a decimal notation; e.g. `6%positive`
/// will abbreviate `xO (xI xH)`.
struct Positive {
  // TYPES
  struct XI {
    std::shared_ptr<Positive> a0;
  };

  struct XO {
    std::shared_ptr<Positive> a0;
  };

  struct XH {};

  using variant_t = std::variant<XI, XO, XH>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Positive() {}

  explicit Positive(XI _v) : v_(std::move(_v)) {}

  explicit Positive(XO _v) : v_(std::move(_v)) {}

  explicit Positive(XH _v) : v_(_v) {}

  static Positive xi(crane::shared_child_slot<Positive> a0) {
    return Positive(XI{a0.take()});
  }

  static Positive xo(crane::shared_child_slot<Positive> a0) {
    return Positive(XO{a0.take()});
  }

  static Positive xh() { return Positive(XH{}); }

  // MANIPULATORS
  ~Positive() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Positive> {
      if (auto *_alt = std::get_if<XI>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      if (auto *_alt = std::get_if<XO>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Positive> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Positive(const Positive &) = default;
  Positive &operator=(const Positive &) = default;
  Positive(Positive &&) = default;
  Positive &operator=(Positive &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// `Z` is a datatype representing the integers in a binary way. An integer is
/// either zero or a strictly positive number (coded as a `positive`) or a
/// strictly negative number (whose opposite is stored as a `positive` value).
/// Numbers in `Z` will also be denoted using a decimal notation; e.g. `(-6)%Z`
/// will abbreviate `Zneg (xO (xI xH))`.
struct Z {
  // TYPES
  struct Z0 {};

  struct Zpos {
    Positive a0;
  };

  struct Zneg {
    Positive a0;
  };

  using variant_t = std::variant<Z0, Zpos, Zneg>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Z() {}

  explicit Z(Z0 _v) : v_(_v) {}

  explicit Z(Zpos _v) : v_(std::move(_v)) {}

  explicit Z(Zneg _v) : v_(std::move(_v)) {}

  static Z z0() { return Z(Z0{}); }

  static Z zpos(Positive a0) { return Z(Zpos{std::move(a0)}); }

  static Z zneg(Positive a0) { return Z(Zneg{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct ListDef {
  template <typename A> static A nth(uint64_t n, const List<A> &l, A default_);
};

struct Pos {
  static Positive succ(const Positive &x);
  static Positive pred_double(const Positive &x);

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A &, A> &&
             std::is_invocable_r_v<A, F &, A &, A &>
  static A iter_op(F &&op, const Positive &p, A a) {
    if (std::holds_alternative<Positive::XI>(p.v())) {
      const auto &[p0] = std::get<Positive::XI>(p.v());
      return op(a, iter_op<A>(op, *p0, op(a, a)));
    } else if (std::holds_alternative<Positive::XO>(p.v())) {
      const auto &[p0] = std::get<Positive::XO>(p.v());
      return iter_op<A>(op, *p0, op(a, a));
    } else {
      return a;
    }
  }

  static uint64_t to_nat(const Positive &x);
  static Positive of_succ_nat(uint64_t n);
};

struct BinInt {
  /// From `Z` to `nat` by rounding negative numbers to 0.
  static uint64_t to_nat(const Z &z);
  /// From `nat` to `Z`.
  static Z of_nat(uint64_t n);
  static Z abs(const Z &z);
};

struct IntDef {
  static Z double_(const Z &x);
  static Z succ_double(const Z &x);
};

struct Uint63Axioms {
  static constexpr uint64_t size = 63;
  /// Translation to Z.
  static bool is_zero(int64_t i);
  static bool is_even(int64_t i);
  static Z to_Z_rec(uint64_t n, int64_t i);
  static Z to_Z(int64_t i);
  static int64_t of_pos_rec(uint64_t n, const Positive &p);
  static int64_t of_pos(const Positive &p);
  static int64_t of_Z(const Z &z);
};

template <typename I, typename A>
concept Sz = requires {
  { I::sz(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};
template <typename I, typename A>
concept Mon = requires {
  { I::munit() } -> std::convertible_to<A>;
  { I::mop(std::declval<A>(), std::declval<A>()) } -> std::convertible_to<A>;
};

struct Rank2BadAnyCast {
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

    tree tins(uint64_t n) const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_tins {
        uint64_t v;
        std::shared_ptr<tree> r;
      };

      struct _after_tins_in_false {
        std::shared_ptr<tree> l;
        uint64_t v;
      };

      using _frame = std::variant<_call, _after_tins, _after_tins_in_false>;
      tree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Leaf>(_self->v())) {
            _result = tree::node(tree::leaf(), n, tree::leaf());
          } else {
            const auto &[l, v, r] = std::get<Node>(_self->v());
            if (n < v) {
              _stack.emplace_back(_after_tins{v, r});
              _stack.emplace_back(_call{l.get()});
            } else {
              _stack.emplace_back(_after_tins_in_false{l, v});
              _stack.emplace_back(_call{r.get()});
            }
          }
        } else if (std::holds_alternative<_after_tins>(_popped)) {
          auto [v, r] = std::move(std::get<_after_tins>(_popped));
          _stack.pop_back();
          _result = tree::node(std::move(_result), v, crane::shared_child(r));
        } else {
          auto [l, v] = std::move(std::get<_after_tins_in_false>(_popped));
          _stack.pop_back();
          _result = tree::node(crane::shared_child(l), v, std::move(_result));
        }
      }
      return _result;
    }

    uint64_t tree_obs() const {
      const tree *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_obs {
        uint64_t v;
        const tree *r;
      };

      struct _after_second_tree_obs {
        uint64_t v;
        uint64_t tree_obs_result;
      };

      using _frame =
          std::variant<_call, _after_first_tree_obs, _after_second_tree_obs>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<Leaf>(_self->v())) {
            _result = 1;
          } else {
            const auto &[l, v, r] = std::get<Node>(_self->v());
            _stack.emplace_back(_after_first_tree_obs{v, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_obs>(_popped)) {
          auto [v, r_ptr] = std::move(std::get<_after_first_tree_obs>(_popped));
          _stack.pop_back();
          const tree &r = *r_ptr;
          _stack.emplace_back(_after_second_tree_obs{v, _result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [v, tree_obs_result] =
              std::move(std::get<_after_second_tree_obs>(_popped));
          _stack.pop_back();
          _result = (tree_obs_result * UINT64_C(7) + v + _result * 3) %
                    UINT64_C(10007);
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

  struct sz_nat {
    static constexpr uint64_t sz(uint64_t n) { return n; }
  };

  static_assert(Sz<sz_nat, uint64_t>);

  struct sz_bool {
    static constexpr uint64_t sz(bool b) {
      if (b) {
        return 1;
      }
      return 0;
    }
  };

  static_assert(Sz<sz_bool, bool>);

  struct sz_tree {
    static uint64_t sz(tree t) { return t.tree_obs(); }
  };

  static_assert(Sz<sz_tree, tree>);

  template <typename SzI, typename T1>
    requires Sz<SzI, T1>
  struct sz_list {
    static uint64_t sz(List<T1> l) {
      return l.template fold_left<uint64_t>(
          [=](uint64_t a, const T1 &x) {
            return (a + SzI::sz(x)) % UINT64_C(10007);
          },
          UINT64_C(0));
    }
  };

  template <typename SzI, typename SzI0, typename T1, typename T2>
    requires Sz<SzI, T1> && Sz<SzI0, T2>
  struct sz_pair {
    static uint64_t sz(std::pair<T1, T2> p) {
      return (SzI::sz(std::move(p.first)) * UINT64_C(3) +
              SzI0::sz(std::move(p.second))) %
             UINT64_C(10007);
    }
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

    template <typename U>
      requires crane_convertible<A, const U &>
    ptree(const ptree<U> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename ptree<U>::PLeaf>(_other.v())) {
              return PLeaf{};
            } else {
              const auto &[a0, a1, a2] =
                  std::get<typename ptree<U>::PNode>(_other.v());
              return PNode{
                  a0 ? std::make_shared<ptree<A>>(crane_convert<ptree<A>>(*a0))
                     : nullptr,
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const U &>) {
                      return crane_convert<A>(a1);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  a2 ? std::make_shared<ptree<A>>(crane_convert<ptree<A>>(*a2))
                     : nullptr};
            }
          }()) {}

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

    uint64_t ob_ptree(const crane::fn<uint64_t(A)> &f) const {
      return this->template pfold<uint64_t>(
          [=, f = f](uint64_t a, const A &x) { return (a * 7 + f(x)) % 10007; },
          UINT64_C(3));
    }

    uint64_t psize() const {
      const ptree<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_psize {
        const ptree<A> *r;
      };

      struct _after_second_psize {
        uint64_t psize_result;
      };

      using _frame =
          std::variant<_call, _after_first_psize, _after_second_psize>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<PLeaf>(_self->v())) {
            _result = 0;
          } else {
            const auto &[l, _, r] = std::get<PNode>(_self->v());
            _stack.emplace_back(_after_first_psize{r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_psize>(_popped)) {
          auto [r_ptr] = std::move(std::get<_after_first_psize>(_popped));
          _stack.pop_back();
          const ptree<A> &r = *r_ptr;
          _stack.emplace_back(_after_second_psize{_result});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [psize_result] =
              std::move(std::get<_after_second_psize>(_popped));
          _stack.pop_back();
          _result = psize_result + _result + 1;
        }
      }
      return _result;
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, T1 &&, A &>
    T1 pfold(F &&f, T1 acc) const {
      const ptree<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ptree<A> *_self;
        T1 acc;
      };

      struct _after_first_pfold {
        A x;
        const ptree<A> *r;
      };

      using _frame = std::variant<_call, _after_first_pfold>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, std::move(acc)});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self, acc] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<PLeaf>(_self->v())) {
            _result = std::move(acc);
          } else {
            const auto &[l, x, r] = std::get<PNode>(_self->v());
            _stack.emplace_back(_after_first_pfold{x, r.get()});
            _stack.emplace_back(_call{l.get(), std::move(acc)});
          }
        } else {
          auto [x, r_ptr] = std::move(std::get<_after_first_pfold>(_popped));
          _stack.pop_back();
          const ptree<A> &r = *r_ptr;
          _stack.emplace_back(_call{r_ptr, f(std::move(_result), x)});
        }
      }
      return _result;
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, A &>
    ptree<T1> pmap(F &&f) const {
      const ptree<A> *_self = this;

      // _stack holds the calls still to run and the work left after each.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_pmap {
        A x;
        const ptree<A> *r;
      };

      struct _after_second_pmap {
        A x;
        ptree<T1> pmap_result;
      };

      using _frame = std::variant<_call, _after_first_pmap, _after_second_pmap>;
      ptree<T1> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto [_self] = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          if (std::holds_alternative<PLeaf>(_self->v())) {
            _result = ptree<T1>::pleaf();
          } else {
            const auto &[l, x, r] = std::get<PNode>(_self->v());
            _stack.emplace_back(_after_first_pmap{x, r.get()});
            _stack.emplace_back(_call{l.get()});
          }
        } else if (std::holds_alternative<_after_first_pmap>(_popped)) {
          auto [x, r_ptr] = std::move(std::get<_after_first_pmap>(_popped));
          _stack.pop_back();
          const ptree<A> &r = *r_ptr;
          _stack.emplace_back(
              _after_second_pmap{std::move(x), std::move(_result)});
          _stack.emplace_back(_call{r_ptr});
        } else {
          auto [x, pmap_result] =
              std::move(std::get<_after_second_pmap>(_popped));
          _stack.pop_back();
          _result = ptree<T1>::pnode(std::move(pmap_result), f(x),
                                     std::move(_result));
        }
      }
      return _result;
    }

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

  static stream sconst(uint64_t n);
  static stream sfrom(uint64_t n);
  static stream smap(const crane::fn<uint64_t(uint64_t)> &f, const stream &s);
  static List<uint64_t> stake(uint64_t k, const stream &s);
  static uint64_t shd(const stream &s);

  struct mon_nat {
    static constexpr uint64_t munit() { return 0; }

    static constexpr uint64_t mop(uint64_t n, uint64_t m) { return n + m; }
  };

  static_assert(Mon<mon_nat, uint64_t>);

  struct mon_bool {
    static constexpr bool munit() { return false; }

    static constexpr bool mop(bool b1, bool b2) { return b1 || b2; }
  };

  static_assert(Mon<mon_bool, bool>);

  template <typename T1> struct mon_list {
    static List<T1> munit() { return List<T1>::nil(); }

    static List<T1> mop(List<T1> a0, List<T1> a1) {
      return a0.app(std::move(a1));
    }
  };

  template <typename MonI, typename MonI0, typename T1, typename T2>
    requires Mon<MonI, T1> && Mon<MonI0, T2>
  struct mon_pair {
    static std::pair<T1, T2> munit() {
      return std::make_pair(MonI::munit(), MonI0::munit());
    }

    static std::pair<T1, T2> mop(std::pair<T1, T2> p, std::pair<T1, T2> q) {
      return std::make_pair(
          MonI::mop(std::move(p.first), std::move(q.first)),
          MonI0::mop(std::move(p.second), std::move(q.second)));
    }
  };

  template <typename MonI, typename A>
    requires Mon<MonI, A>
  static A mconcat(const List<A> &l) {
    return l.template fold_right<A>(MonI::mop, MonI::munit());
  }

  template <typename A> using st = crane::fn<std::pair<A, uint64_t>(uint64_t)>;

  template <typename A> static st<A> sret(A a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  template <typename A, typename B>
  static st<B> sbind(std::type_identity_t<st<A>> m,
                     std::type_identity_t<crane::fn<st<B>(A)>> f) {
    return [=, f = std::move(f), m = std::move(m)](uint64_t s) {
      auto [a, s_] = m(s);
      return crane::apply2(f, std::move(a), s_);
    };
  }

  static inline const st<uint64_t> sget =
      [](uint64_t s) { return std::make_pair(s, s); };
  static st<std::monostate> sput(uint64_t n);

  struct r3 {
    uint64_t ra;
    List<uint64_t> rb;
    bool rc;
  };

  static stream stl(const stream &s);

  struct rose {
    // TYPES
    struct RNode {
      uint64_t a0;
      std::shared_ptr<List<rose>> a1;
    };

    using variant_t = std::variant<RNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rose() {}

    explicit rose(RNode _v) : v_(std::move(_v)) {}

    static rose rnode(uint64_t a0, List<rose> a1) {
      return rose(RNode{a0, std::make_shared<List<rose>>(std::move(a1))});
    }

    // MANIPULATORS
    ~rose() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<std::shared_ptr<rose>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<RNode>(&_v)) {
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            auto _lp = _alt->a1.get();
            while (std::holds_alternative<List<rose>::Cons>(_lp->v())) {
              auto &_lc = std::get<List<rose>::Cons>(_lp->v_mut());
              _stack.push_back(std::make_shared<rose>(std::move(_lc.a)));
              if (_lc.l && _lc.l.use_count() == 1) {
                std::atomic_thread_fence(std::memory_order_acquire);
                _lp = _lc.l.get();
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

    template <typename F>
      requires std::is_invocable_r_v<uint64_t, F &, const uint64_t &>
    rose rose_map(F &&f) const {
      const auto &[n, ks] = std::get<RNode>(this->v());
      return rose::rnode(f(n),
                         ks->template map<rose>(
                             [=](rose _x0) -> rose {
                               return _x0.rose_map(f);
                             }));
    }

    uint64_t rose_size() const {
      const auto &[_, ks] = std::get<RNode>(this->v());
      return ks->template fold_right<uint64_t>(
          [](const rose &k, uint64_t a) { return k.rose_size() + a; },
          UINT64_C(0)) +
             1;
    }

    uint64_t rose_obs() const {
      const auto &[n, ks] = std::get<RNode>(this->v());
      return (n + ks->template fold_left<uint64_t>(
                      [](uint64_t a, const rose &k) {
                        return (a * 3 + k.rose_obs()) % UINT64_C(10007);
                      },
                      UINT64_C(1))) %
             UINT64_C(10007);
    }

    template <typename P, typename F> P rose_rec(F &&rNode) const {
      return this->template rose_rect<P>(rNode);
    }

    template <typename P, typename F> P rose_rect(F &&rNode) const {
      const auto &[n, l] = std::get<RNode>(this->v());
      return rNode(n, *l);
    }
  };

  struct mterm;
  struct mlist;

  struct mterm {
    // TYPES
    struct MLit {
      uint64_t a0;
    };

    struct MAdd {
      std::shared_ptr<mterm> a0;
      std::shared_ptr<mlist> a1;
    };

    using variant_t = std::variant<MLit, MAdd>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mterm() {}

    explicit mterm(MLit _v) : v_(std::move(_v)) {}

    explicit mterm(MAdd _v) : v_(std::move(_v)) {}

    static mterm mlit(uint64_t a0) { return mterm(MLit{a0}); }

    static mterm madd(crane::shared_child_slot<mterm> a0, mlist a1) {
      return mterm(MAdd{a0.take(), std::make_shared<mlist>(std::move(a1))});
    }

    // MANIPULATORS
    ~mterm() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<MAdd>(&_v)) {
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
        if (auto *_sp = crane::any_cast<std::shared_ptr<mterm>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<mlist>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<mlist::MCons>(&_pv)) {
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

    mterm(const mterm &) = default;
    mterm &operator=(const mterm &) = default;
    mterm(mterm &&) = default;
    mterm &operator=(mterm &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct mlist {
    // TYPES
    struct MNil {};

    struct MCons {
      std::shared_ptr<mterm> a0;
      std::shared_ptr<mlist> a1;
    };

    using variant_t = std::variant<MNil, MCons>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    mlist() {}

    explicit mlist(MNil _v) : v_(_v) {}

    explicit mlist(MCons _v) : v_(std::move(_v)) {}

    static mlist mnil() { return mlist(MNil{}); }

    static mlist mcons(mterm a0, crane::shared_child_slot<mlist> a1) {
      return mlist(MCons{std::make_shared<mterm>(std::move(a0)), a1.take()});
    }

    // MANIPULATORS
    ~mlist() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<MCons>(&_v)) {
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
        if (auto *_sp = crane::any_cast<std::shared_ptr<mlist>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<mterm>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<mterm::MAdd>(&_pv)) {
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

    mlist(const mlist &) = default;
    mlist &operator=(const mlist &) = default;
    mlist(mlist &&) = default;
    mlist &operator=(mlist &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P mterm_rect(F &&mLit, G &&mAdd, const mterm &m) {
    if (std::holds_alternative<mterm::MLit>(m.v())) {
      const auto &[n] = std::get<mterm::MLit>(m.v());
      return mLit(n);
    } else {
      const auto &[m0, m1] = std::get<mterm::MAdd>(m.v());
      return mAdd(*m0, mterm_rect<P>(mLit, mAdd, *m0), *m1);
    }
  }

  template <typename P, typename F, typename G>
  static P mterm_rec(F &&mLit, G &&mAdd, const mterm &m) {
    return mterm_rect<P>(mLit, mAdd, m);
  }

  template <typename P, typename F>
  static P mlist_rect(P mNil, F &&mCons, const mlist &m) {
    if (std::holds_alternative<mlist::MNil>(m.v())) {
      return mNil;
    }
    const auto &[m0, m1] = std::get<mlist::MCons>(m.v());
    return mCons(*m0, *m1, mlist_rect<P>(std::move(mNil), mCons, *m1));
  }

  template <typename P, typename F>
  static P mlist_rec(P mNil, F &&mCons, const mlist &m) {
    return mlist_rect<P>(std::move(mNil), mCons, m);
  }

  static uint64_t mt_obs(const mterm &t);
  static uint64_t ml_obs(const mlist &l);

  struct big7 {
    uint64_t r7a;
    bool r7b;
    List<uint64_t> r7c;
    std::optional<uint64_t> r7d;
    Z r7e;
    pt r7f;
    tree r7g;
  };

  static uint64_t r7_obs(const big7 &r);

  template <typename A> static A pick(bool b, A x, A y) {
    if (b) {
      return x;
    }
    return y;
  }

  template <typename A> static A hd_or(A d, const List<A> &l) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return d;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  }

  template <typename A, typename F>
    requires std::is_invocable_r_v<A, F &, A> &&
             std::is_invocable_r_v<A, F &, const A &>
  static A twice(F &&f, const A &x) {
    return f(f(x));
  }

  template <typename A> static A nth_or(const List<A> &l, uint64_t n, A d) {
    return ListDef::nth<A>(n, l, std::move(d));
  }

  static uint64_t i2n(int64_t i);
  static int64_t n2i(uint64_t n);
  static inline const int64_t i10007 =
      Uint63Axioms::of_Z(
          Z::zpos(
              Positive::xi(
                  Positive::xi(
                      Positive::xi(
                          Positive::xo(
                              Positive::xi(Positive::xo(
                                  Positive::xo(
                                      Positive::xo(
                                          Positive::xi(
                                              Positive::xi(Positive::xi(
                                                  Positive::xo(Positive::xo(
                                                      Positive::xh())))))))))))))));

  struct rs {
    std::string sn;
    List<uint64_t> sl;
  };

  template <typename A> struct box {
    // DATA
    A a0;

    // ACCESSORS
    box<A> clone() const { return {a0}; }

    template <typename U>
      requires crane_convertible<U, const A &>
    operator box<U>() const {
      return {[&]() -> U {
        if constexpr (crane_convertible<U, const A &>) {
          return crane_convert<U>(a0);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static box<A> box0(A a0) { return {std::move(a0)}; }

    template <typename F>
      requires std::is_invocable_r_v<uint64_t, F &, const A &>
    uint64_t ob_box(F &&f) const {
      const auto &[x] = *this;
      return f(x) + 2;
    }

    template <typename T1, typename F> T1 box_rec(F &&box0) const {
      return this->template box_rect<T1>(box0);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    T1 box_rect(F &&box0) const {
      const auto &[a] = *this;
      return box0(a);
    }
  };

  template <typename A> struct two {
    // DATA
    A a0;
    A a1;

    // ACCESSORS
    two<A> clone() const { return {a0, a1}; }

    template <typename U>
      requires crane_convertible<U, const A &>
    operator two<U>() const {
      return {[&]() -> U {
                if constexpr (crane_convertible<U, const A &>) {
                  return crane_convert<U>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              [&]() -> U {
                if constexpr (crane_convertible<U, const A &>) {
                  return crane_convert<U>(a1);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
    }

    // CREATORS
    static two<A> two0(A a0, A a1) { return {std::move(a0), std::move(a1)}; }

    template <typename F>
      requires std::is_invocable_r_v<uint64_t, F &, const A &>
    uint64_t ob_two(F &&f) const {
      const auto &[x, y] = *this;
      return (f(x) * 5 + f(y)) % 10007;
    }

    template <typename T1, typename F> T1 two_rec(F &&two0) const {
      return this->template two_rect<T1>(two0);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &, const A &>
    T1 two_rect(F &&two0) const {
      const auto &[a, a0] = *this;
      return two0(a, a0);
    }
  };

  static uint64_t b2n(bool b);

  template <typename A, typename F>
  static uint64_t ob_option(F &&f, const std::optional<A> &o) {
    if (o.has_value()) {
      const A &x = *o;
      return f(x) + 1;
    }
    return 0;
  }

  template <typename A>
  static uint64_t ob_list(const std::type_identity_t<crane::fn<uint64_t(A)>> &f,
                          const List<A> &l) {
    return l.template fold_left<uint64_t>(
        [=, f = f](uint64_t a, const A &x) {
          return (a * 3 + f(x) + 1) % 10007;
        },
        UINT64_C(1));
  }

  template <typename F, typename G> using ntr = crane::fn<G(F)>;

  template <typename F, typename G, typename H, typename X, typename I,
            typename J>
  static crane::rebind_t<H, X> compose_nt(I &&a, J &&b,
                                          crane::rebind_t<F, X> x) {
    return b(std::type_identity<X>{}, a(std::type_identity<X>{}, std::move(x)));
  }

  template <typename F, typename G, typename X, typename H>
  static List<crane::rebind_t<G, X>>
  lift_list(H &&h, const List<crane::rebind_t<F, X>> &l) {
    return l.template map<crane::rebind_t<G, X>>(
        std::bind_front(h, std::type_identity<X>{}));
  }

  template <typename F, typename G> struct ntbox {
    crane::fn<G(F)> run_nt;

    // ACCESSORS
    template <typename U0, typename U1>
      requires crane_convertible<U0, const F &> &&
               crane_convertible<U1, const G &>
    operator ntbox<U0, U1>() const {
      return {crane_convert<crane::fn<U1(U0)>>(run_nt)};
    }
  };

  template <typename F, typename G, typename X>
  static crane::rebind_t<G, X> run_nt(const ntbox<F, G> &n,
                                      crane::rebind_t<F, X> x) {
    return crane_container_cast<crane::rebind_t<G, X>>(
        n.run_nt(crane_container_cast<F>(std::move(x))));
  }

  template <typename X> static std::optional<X> nt3(std::optional<X> a) {
    return a;
  }

  template <typename F> static uint64_t use_option_option(F &&h) {
    return (
        ob_list<std::optional<List<uint64_t>>>(
            [](std::optional<List<uint64_t>> _x0) -> uint64_t {
              return ob_option<List<uint64_t>>(
                  [](const List<uint64_t> &l) {
                    return l.template fold_left<uint64_t>(
                        [](uint64_t _x0, uint64_t _x1) -> uint64_t {
                          return _x0 + _x1;
                        },
                        UINT64_C(0));
                  },
                  _x0);
            },
            List<std::optional<List<uint64_t>>>::cons(
                std::optional<List<uint64_t>>(),
                List<std::optional<List<uint64_t>>>::cons(
                    std::optional<List<uint64_t>>(),
                    List<std::optional<List<uint64_t>>>::nil()))
                .template map<std::optional<List<uint64_t>>>(
                    std::bind_front(h, std::type_identity<List<uint64_t>>{}))) *
        3 +
        ob_option<uint64_t>(
            [](uint64_t n) { return n; },
            h(std::type_identity<uint64_t>{},
              std::make_optional<uint64_t>(UINT64_C(1))))) %
           10007;
  }

  static inline const uint64_t t_1 = []() {
    return List<crane::fn<std::optional<crane::obj>(std::optional<crane::obj>)>>::of(
        {
            [](auto &&a0)
                 -> decltype(auto) {
                  return nt3<crane::obj>(std::forward<decltype(a0)>(a0));
                },
            [](auto &&a0)
                 -> decltype(auto) {
                  return nt3<crane::obj>(std::forward<decltype(a0)>(a0));
                },
            [](auto &&a0)
                 -> decltype(auto) {
                  return nt3<crane::obj>(std::forward<decltype(a0)>(a0));
                }})
               .template fold_left<uint64_t>(
                   [](uint64_t acc, const auto &h) {
                     return (
                         acc * 5 +
                         use_option_option([=]<typename X>(
                             std::type_identity<X>,
                             const std::optional<X> &x) -> std::optional<X> {
                           return crane_convert<std::optional<X>>(h(x));
                         })) %
                            10007;
                   },
                   UINT64_C(0)) %
           UINT64_C(10007);
  }();
};

template <typename A> A ListDef::nth(uint64_t n, const List<A> &l, A default_) {
  if (n == 0) {
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[x, _] = std::get<typename List<A>::Cons>(l.v());
    return x;
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<A>::Nil>(l.v())) {
      return default_;
    }
    const auto &[_, l_] = std::get<typename List<A>::Cons>(l.v());
    return nth<A>(m, *l_, std::move(default_));
  }
}
