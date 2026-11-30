#pragma once
/// @file
/// Crane bug (Ephyra round 33, FZ_RANK2, pre-existing, not minimised):
/// Expected: runs and prints what vm_compute gives. Actual: aborts with an
/// uncaught std::bad_any_cast: a box read at a shape it was not stored in.

#include "crane_fn.h"
#include "fn.h"
#include "lazy.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>

template <typename A> struct List;
struct Positive;
struct Z;

/// Implementation of `NAxiomsSig` by `nat`
struct Nat {};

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
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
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
    requires std::is_invocable_r_v<T1, F0 &, A &, T1 &&>
  T1 fold_right(F0 &&f, T1 a0) const {
    const List<A> *_self = this;

    // Explicit stack replaces the non-tail recursion of fold_right: _call
    // frames are pending calls, _after frames resume a caller.
    struct _call {
      const List<A> *_self;
    };

    struct _after_fold_right_in_Cons {
      A a1;
    };

    using _frame = std::variant<_call, _after_fold_right_in_Cons>;
    T1 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{_self});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const List<A> *_self = _f._self;
        auto &&_sv = *_self;
        if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
          _result = a0;
        } else {
          const auto &[a1, a2] = std::get<typename List<A>::Cons>(_sv.v());
          _stack.emplace_back(_after_fold_right_in_Cons{a1});
          _stack.emplace_back(_call{crane_raw(a2)});
        }
      } else {
        auto _f = std::move(std::get<_after_fold_right_in_Cons>(_popped));
        _stack.pop_back();
        auto a1 = std::move(_f.a1);
        _result = f(a1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &&, const A &>
  T1 fold_left(F0 &&f, T1 a0) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const List<A> *_loop_self = this;
    T1 _loop_a0 = std::move(a0);
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return _loop_a0;
      } else {
        const auto &[a1, a2] = std::get<typename List<A>::Cons>(_sv.v());
        _loop_self = crane_raw(a2);
        _loop_a0 = f(std::move(_loop_a0), a1);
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
    const List<A> *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0, a1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a0), nullptr);
        List<T1> &_node =
            (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
        _loop_self = crane_raw(a1);
        continue;
      }
    }
    return std::move(*_root);
  }

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0, a1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a0, nullptr);
        List<A> &_node =
            (_write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        _loop_self = crane_raw(a1);
        continue;
      }
    }
    return std::move(*_root);
  }
};

/// positive is a datatype representing the strictly positive integers
/// in a binary way. Starting from 1 (represented by `xH`), one can
/// add a new least significant digit via `xO` (digit 0) or `xI` (digit 1).
/// Numbers in positive will also be denoted using a decimal notation;
/// e.g. `6%positive` will abbreviate `xO (xI xH)`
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

/// Z is a datatype representing the integers in a binary way.
/// An integer is either zero or a strictly positive number
/// (coded as a positive) or a strictly negative number
/// (whose opposite is stored as a positive value).
/// Numbers in Z will also be denoted using a decimal notation;
/// e.g. `(-6)%Z` will abbreviate `Zneg (xO (xI xH))`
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
  template <typename T1>
  static T1 nth(uint64_t n, const List<T1> &l, T1 default0);
};

struct Pos {
  static Positive succ(const Positive &x);
  static Positive pred_double(const Positive &x);

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, T1 &, T1 &>
  static T1 iter_op(F0 &&op, const Positive &p, T1 a) {
    if (std::holds_alternative<typename Positive::XI>(p.v())) {
      const auto &[a0] = std::get<typename Positive::XI>(p.v());
      return op(a, iter_op<T1>(op, *a0, op(a, a)));
    } else if (std::holds_alternative<typename Positive::XO>(p.v())) {
      const auto &[a0] = std::get<typename Positive::XO>(p.v());
      return iter_op<T1>(op, *a0, op(a, a));
    } else {
      return a;
    }
  }

  static uint64_t to_nat(const Positive &x);
  static Positive of_succ_nat(uint64_t n);
};

struct BinInt {
  /// From `Z` to `nat` by rounding negative numbers to 0
  static uint64_t to_nat(const Z &z);
  /// From `nat` to `Z`
  static Z of_nat(uint64_t n);
  static Z abs(const Z &z);
};

struct IntDef {
  static Z double_(const Z &x);
  static Z succ_double(const Z &x);
};

struct Uint63Axioms {
  static constexpr uint64_t size = 63;
  /// Translation to Z
  static bool is_zero(int64_t i);
  static bool is_even(int64_t i);
  static Z to_Z_rec(uint64_t n, int64_t i);
  static Z to_Z(int64_t x0_);
  static int64_t of_pos_rec(uint64_t n, const Positive &p);
  static int64_t of_pos(const Positive &x0_);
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

      // Explicit stack replaces the non-tail recursion of tins: _call frames
      // are pending calls, _after frames resume a caller.
      struct _call {
        const tree *_self;
      };

      struct _after_tins_in_false {
        std::shared_ptr<tree> a0;
        uint64_t a1;
      };

      struct _after_tins_in_true {
        uint64_t a1;
        std::shared_ptr<tree> a2;
      };

      using _frame =
          std::variant<_call, _after_tins_in_false, _after_tins_in_true>;
      tree _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto _f = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const tree *_self = _f._self;
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree::Leaf>(_sv.v())) {
            _result = tree::node(tree::leaf(), n, tree::leaf());
          } else {
            const auto &[a0, a1, a2] = std::get<typename tree::Node>(_sv.v());
            if (n < a1) {
              _stack.emplace_back(_after_tins_in_true{a1, a2});
              _stack.emplace_back(_call{crane_raw(a0)});
            } else {
              _stack.emplace_back(_after_tins_in_false{a0, a1});
              _stack.emplace_back(_call{crane_raw(a2)});
            }
          }
        } else if (std::holds_alternative<_after_tins_in_false>(_popped)) {
          auto _f = std::move(std::get<_after_tins_in_false>(_popped));
          _stack.pop_back();
          std::shared_ptr<tree> a0 = std::move(_f.a0);
          uint64_t a1 = _f.a1;
          _result = tree::node(crane::shared_child(a0), a1, std::move(_result));
        } else {
          auto _f = std::move(std::get<_after_tins_in_true>(_popped));
          _stack.pop_back();
          uint64_t a1 = _f.a1;
          std::shared_ptr<tree> a2 = std::move(_f.a2);
          _result = tree::node(std::move(_result), a1, crane::shared_child(a2));
        }
      }
      return _result;
    }

    uint64_t tree_obs() const {
      const tree *_self = this;

      // Explicit stack replaces the non-tail recursion of tree_obs: _call
      // frames are pending calls, _after frames resume a caller.
      struct _call {
        const tree *_self;
      };

      struct _after_tree_obs_in_Node {
        uint64_t a1;
        const tree *a2;
      };

      struct _after_tree_obs_in_Node_2 {
        uint64_t a1;
        uint64_t _tmp2;
      };

      using _frame = std::variant<_call, _after_tree_obs_in_Node,
                                  _after_tree_obs_in_Node_2>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto _f = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const tree *_self = _f._self;
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree::Leaf>(_sv.v())) {
            _result = 1;
          } else {
            const auto &[a0, a1, a2] = std::get<typename tree::Node>(_sv.v());
            _stack.emplace_back(_after_tree_obs_in_Node{a1, crane_raw(a2)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (std::holds_alternative<_after_tree_obs_in_Node>(_popped)) {
          auto _f = std::move(std::get<_after_tree_obs_in_Node>(_popped));
          _stack.pop_back();
          uint64_t a1 = _f.a1;
          const tree &a2 = *_f.a2;
          _stack.emplace_back(_after_tree_obs_in_Node_2{a1, _result});
          _stack.emplace_back(_call{_f.a2});
        } else {
          auto _f = std::move(std::get<_after_tree_obs_in_Node_2>(_popped));
          _stack.pop_back();
          uint64_t a1 = _f.a1;
          auto _once1 = _f._tmp2 * UINT64_C(7) + a1 + _result * 3;
          _result = _once1 % UINT64_C(10007);
        }
      }
      return _result;
    }

    template <typename T1, typename F1> T1 tree_rec(T1 f, F1 &&f0) const {
      return this->template tree_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 tree_rect(T1 f, F1 &&f0) const {
      const tree *_self = this;

      // Explicit stack replaces the non-tail recursion of tree_rect: _call
      // frames are pending calls, _after frames resume a caller.
      struct _call {
        const tree *_self;
      };

      struct _after_tree_rect_in_Node {
        std::shared_ptr<tree> a0;
        uint64_t a1;
        const tree *a2;
      };

      struct _after_tree_rect_in_Node_2 {
        std::shared_ptr<tree> a0;
        uint64_t a1;
        const tree *a2;
        T1 _tmp2;
      };

      using _frame = std::variant<_call, _after_tree_rect_in_Node,
                                  _after_tree_rect_in_Node_2>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto _f = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const tree *_self = _f._self;
          auto &&_sv = *_self;
          if (std::holds_alternative<typename tree::Leaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[a0, a1, a2] = std::get<typename tree::Node>(_sv.v());
            _stack.emplace_back(_after_tree_rect_in_Node{a0, a1,
                                                         crane_raw(a2)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (std::holds_alternative<_after_tree_rect_in_Node>(_popped)) {
          auto _f = std::move(std::get<_after_tree_rect_in_Node>(_popped));
          _stack.pop_back();
          std::shared_ptr<tree> a0 = std::move(_f.a0);
          uint64_t a1 = _f.a1;
          const tree &a2 = *_f.a2;
          _stack.emplace_back(_after_tree_rect_in_Node_2{std::move(a0), a1, &a2,
                                                         std::move(_result)});
          _stack.emplace_back(_call{_f.a2});
        } else {
          auto _f = std::move(std::get<_after_tree_rect_in_Node_2>(_popped));
          _stack.pop_back();
          std::shared_ptr<tree> a0 = std::move(_f.a0);
          uint64_t a1 = _f.a1;
          const tree &a2 = *_f.a2;
          _result = f0(*a0, std::move(_f._tmp2), a1, a2, std::move(_result));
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
    constexpr static uint64_t sz(uint64_t n) { return n; }
  };

  static_assert(Sz<sz_nat, uint64_t>);

  struct sz_bool {
    constexpr static uint64_t sz(bool b) {
      if (b) {
        return 1;
      }
      return 0;
    }
  };

  static_assert(Sz<sz_bool, bool>);

  struct sz_tree {
    static uint64_t sz(tree a0) { return a0.tree_obs(); }
  };

  static_assert(Sz<sz_tree, tree>);

  template <typename _tcI0, typename T1>
    requires Sz<_tcI0, T1>
  struct sz_list {
    static uint64_t sz(List<T1> l) {
      return l.template fold_left<uint64_t>(
          [=](uint64_t a, const T1 &x) {
            auto _once1 = a + _tcI0::sz(x);
            return _once1 % UINT64_C(10007);
          },
          UINT64_C(0));
    }
  };

  template <typename _tcI0, typename _tcI1, typename T1, typename T2>
    requires Sz<_tcI0, T1> && Sz<_tcI1, T2>
  struct sz_pair {
    static uint64_t sz(std::pair<T1, T2> p) {
      auto _once1 = _tcI0::sz(std::move(p.first)) * UINT64_C(3) +
                    _tcI1::sz(std::move(p.second));
      return _once1 % UINT64_C(10007);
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

    template <typename CraneU>
    ptree(const ptree<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename ptree<CraneU>::PLeaf>(
                    _other.v())) {
              return PLeaf{};
            } else {
              const auto &[a0, a1, a2] =
                  std::get<typename ptree<CraneU>::PNode>(_other.v());
              return PNode{
                  (a0 ? std::make_shared<ptree<A>>(crane_convert<ptree<A>>(*a0))
                      : nullptr),
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const CraneU &>) {
                      return crane_convert<A>(a1);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  (a2 ? std::make_shared<ptree<A>>(crane_convert<ptree<A>>(*a2))
                      : nullptr)};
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

    uint64_t ob_ptree(crane::fn<uint64_t(A)> f) const {
      return this->template pfold<uint64_t>(
          [=, f = std::move(f)](uint64_t a, const A &x) {
            auto _once1 = a * 7 + f(x);
            return _once1 % UINT64_C(10007);
          },
          UINT64_C(3));
    }

    uint64_t psize() const {
      const ptree<A> *_self = this;

      // Explicit stack replaces the non-tail recursion of psize: _call frames
      // are pending calls, _after frames resume a caller.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_psize_in_PNode {
        const ptree<A> *a2;
      };

      struct _after_psize_in_PNode_2 {
        uint64_t _tmp2;
      };

      using _frame =
          std::variant<_call, _after_psize_in_PNode, _after_psize_in_PNode_2>;
      uint64_t _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto _f = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const ptree<A> *_self = _f._self;
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = 0;
          } else {
            const auto &[a0, _, a2] =
                std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(_after_psize_in_PNode{crane_raw(a2)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (std::holds_alternative<_after_psize_in_PNode>(_popped)) {
          auto _f = std::move(std::get<_after_psize_in_PNode>(_popped));
          _stack.pop_back();
          const ptree<A> &a2 = *_f.a2;
          _stack.emplace_back(_after_psize_in_PNode_2{_result});
          _stack.emplace_back(_call{_f.a2});
        } else {
          auto _f = std::move(std::get<_after_psize_in_PNode_2>(_popped));
          _stack.pop_back();
          _result = ((_f._tmp2 + _result) + 1);
        }
      }
      return _result;
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, T1 &&, A &>
    T1 pfold(F0 &&f, T1 acc) const {
      const ptree<A> *_self = this;

      // Explicit stack replaces the non-tail recursion of pfold: _call frames
      // are pending calls, _after frames resume a caller.
      struct _call {
        const ptree<A> *_self;
        T1 acc;
      };

      struct _after_pfold_in_PNode {
        A a1;
        const ptree<A> *a2;
      };

      using _frame = std::variant<_call, _after_pfold_in_PNode>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self, std::move(acc)});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto _f = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const ptree<A> *_self = _f._self;
          auto acc = std::move(_f.acc);
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = std::move(acc);
          } else {
            const auto &[a0, a1, a2] =
                std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(_after_pfold_in_PNode{a1, crane_raw(a2)});
            _stack.emplace_back(_call{crane_raw(a0), std::move(acc)});
          }
        } else {
          auto _f = std::move(std::get<_after_pfold_in_PNode>(_popped));
          _stack.pop_back();
          auto a1 = std::move(_f.a1);
          const ptree<A> &a2 = *_f.a2;
          _stack.emplace_back(_call{_f.a2, f(std::move(_result), a1)});
        }
      }
      return _result;
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, A &>
    ptree<T1> pmap(F0 &&f) const {
      const ptree<A> *_self = this;

      // Explicit stack replaces the non-tail recursion of pmap: _call frames
      // are pending calls, _after frames resume a caller.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_pmap_in_PNode {
        A a1;
        const ptree<A> *a2;
      };

      struct _after_pmap_in_PNode_2 {
        A a1;
        ptree<T1> _tmp2;
      };

      using _frame =
          std::variant<_call, _after_pmap_in_PNode, _after_pmap_in_PNode_2>;
      ptree<T1> _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto _f = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const ptree<A> *_self = _f._self;
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = ptree<T1>::pleaf();
          } else {
            const auto &[a0, a1, a2] =
                std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(_after_pmap_in_PNode{a1, crane_raw(a2)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (std::holds_alternative<_after_pmap_in_PNode>(_popped)) {
          auto _f = std::move(std::get<_after_pmap_in_PNode>(_popped));
          _stack.pop_back();
          auto a1 = std::move(_f.a1);
          const ptree<A> &a2 = *_f.a2;
          _stack.emplace_back(
              _after_pmap_in_PNode_2{std::move(a1), std::move(_result)});
          _stack.emplace_back(_call{_f.a2});
        } else {
          auto _f = std::move(std::get<_after_pmap_in_PNode_2>(_popped));
          _stack.pop_back();
          auto a1 = std::move(_f.a1);
          _result =
              ptree<T1>::pnode(std::move(_f._tmp2), f(a1), std::move(_result));
        }
      }
      return _result;
    }

    template <typename T1, typename F1> T1 ptree_rec(T1 f, F1 &&f0) const {
      return this->template ptree_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 ptree_rect(T1 f, F1 &&f0) const {
      const ptree<A> *_self = this;

      // Explicit stack replaces the non-tail recursion of ptree_rect: _call
      // frames are pending calls, _after frames resume a caller.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_ptree_rect_in_PNode {
        std::shared_ptr<ptree<A>> a0;
        A a1;
        const ptree<A> *a2;
      };

      struct _after_ptree_rect_in_PNode_2 {
        std::shared_ptr<ptree<A>> a0;
        A a1;
        const ptree<A> *a2;
        T1 _tmp2;
      };

      using _frame = std::variant<_call, _after_ptree_rect_in_PNode,
                                  _after_ptree_rect_in_PNode_2>;
      T1 _result{};
      crane::small_vector<_frame> _stack;
      _stack.emplace_back(_call{_self});
      while (!_stack.empty()) {
        _frame &_popped = _stack.back();
        if (std::holds_alternative<_call>(_popped)) {
          auto _f = std::move(std::get<_call>(_popped));
          _stack.pop_back();
          const ptree<A> *_self = _f._self;
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[a0, a1, a2] =
                std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(
                _after_ptree_rect_in_PNode{a0, a1, crane_raw(a2)});
            _stack.emplace_back(_call{crane_raw(a0)});
          }
        } else if (std::holds_alternative<_after_ptree_rect_in_PNode>(_popped)) {
          auto _f = std::move(std::get<_after_ptree_rect_in_PNode>(_popped));
          _stack.pop_back();
          std::shared_ptr<ptree<A>> a0 = std::move(_f.a0);
          auto a1 = std::move(_f.a1);
          const ptree<A> &a2 = *_f.a2;
          _stack.emplace_back(_after_ptree_rect_in_PNode_2{
              std::move(a0), std::move(a1), &a2, std::move(_result)});
          _stack.emplace_back(_call{_f.a2});
        } else {
          auto _f = std::move(std::get<_after_ptree_rect_in_PNode_2>(_popped));
          _stack.pop_back();
          std::shared_ptr<ptree<A>> a0 = std::move(_f.a0);
          auto a1 = std::move(_f.a1);
          const ptree<A> &a2 = *_f.a2;
          _result = f0(*a0, std::move(_f._tmp2), a1, a2, std::move(_result));
        }
      }
      return _result;
    }
  };

  struct stream {
    // TYPES
    template <typename CraneS0 = stream> struct SCons_ {
      uint64_t a0;
      CraneS0 a1;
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
    constexpr static uint64_t munit() { return 0; }

    constexpr static uint64_t mop(uint64_t a0, uint64_t a1) { return a0 + a1; }
  };

  static_assert(Mon<mon_nat, uint64_t>);

  struct mon_bool {
    constexpr static bool munit() { return false; }

    constexpr static bool mop(bool a0, bool a1) { return (a0 || a1); }
  };

  static_assert(Mon<mon_bool, bool>);

  template <typename T1> struct mon_list {
    static List<T1> munit() { return List<T1>::nil(); }

    static List<T1> mop(List<T1> a0, List<T1> a1) {
      return a0.app(std::move(a1));
    }
  };

  template <typename _tcI0, typename _tcI1, typename T1, typename T2>
    requires Mon<_tcI0, T1> && Mon<_tcI1, T2>
  struct mon_pair {
    static std::pair<T1, T2> munit() {
      return std::make_pair(_tcI0::munit(), _tcI1::munit());
    }

    static std::pair<T1, T2> mop(std::pair<T1, T2> p, std::pair<T1, T2> q) {
      return std::make_pair(
          _tcI0::mop(std::move(p.first), std::move(q.first)),
          _tcI1::mop(std::move(p.second), std::move(q.second)));
    }
  };

  /// @tparam _tcI0 instance of class Mon
  template <typename _tcI0, typename T1>
    requires Mon<_tcI0, T1>
  static T1 mconcat(const List<T1> &l) {
    return l.template fold_right<T1>(_tcI0::mop, _tcI0::munit());
  }

  template <typename a> using st = crane::fn<std::pair<a, uint64_t>(uint64_t)>;

  template <typename T1> static st<T1> sret(T1 a) {
    return [=, a = std::move(a)](uint64_t s) { return std::make_pair(a, s); };
  }

  template <typename T1, typename T2>
  static st<T2> sbind(std::type_identity_t<st<T1>> m,
                      std::type_identity_t<crane::fn<st<T2>(T1)>> f) {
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
            while (std::holds_alternative<typename List<rose>::Cons>(_lp->v())) {
              auto &_lc = std::get<typename List<rose>::Cons>(_lp->v_mut());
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

    template <typename F0>
      requires std::is_invocable_r_v<uint64_t, F0 &, const uint64_t &>
    rose rose_map(F0 &&f) const {
      const auto &[a0, a1] = std::get<typename rose::RNode>(this->v());
      const List<rose> &a1_value = *a1;
      return rose::rnode(f(a0),
                         a1_value.template map<rose>(
                             [=](rose _x0) -> rose {
                               return _x0.rose_map(f);
                             }));
    }

    uint64_t rose_size() const {
      const auto &[_, a1] = std::get<typename rose::RNode>(this->v());
      const List<rose> &a1_value = *a1;
      return (a1_value.template fold_right<uint64_t>(
                  [](const rose &k, uint64_t a) { return k.rose_size() + a; },
                  UINT64_C(0)) +
              1);
    }

    uint64_t rose_obs() const {
      const auto &[a0, a1] = std::get<typename rose::RNode>(this->v());
      const List<rose> &a1_value = *a1;
      auto _once2 = a0 + a1_value.template fold_left<uint64_t>(
                             [](uint64_t a, const rose &k) {
                               auto _once1 = a * 3 + k.rose_obs();
                               return _once1 % UINT64_C(10007);
                             },
                             UINT64_C(1));
      return _once2 % UINT64_C(10007);
    }

    template <typename T1, typename F0> T1 rose_rec(F0 &&f) const {
      return this->template rose_rect<T1>(f);
    }

    template <typename T1, typename F0> T1 rose_rect(F0 &&f) const {
      const auto &[a0, a1] = std::get<typename rose::RNode>(this->v());
      return f(a0, *a1);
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
          if (*_sp && (*_sp).use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<mlist>>(&_cur)) {
            if (*_sp && (*_sp).use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<typename mlist::MCons>(&_pv)) {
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
          if (*_sp && (*_sp).use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<mterm>>(&_cur)) {
            if (*_sp && (*_sp).use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<typename mterm::MAdd>(&_pv)) {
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

  template <typename T1, typename F0, typename F1>
    requires std::is_invocable_r_v<T1, F0 &, const uint64_t &>
  static T1 mterm_rect(F0 &&f, F1 &&f0, const mterm &m) {
    if (std::holds_alternative<typename mterm::MLit>(m.v())) {
      const auto &[a0] = std::get<typename mterm::MLit>(m.v());
      return f(a0);
    } else {
      const auto &[a0, a1] = std::get<typename mterm::MAdd>(m.v());
      return f0(*a0, mterm_rect<T1>(f, f0, *a0), *a1);
    }
  }

  template <typename T1, typename F0, typename F1>
  static T1 mterm_rec(F0 &&f, F1 &&f0, const mterm &m) {
    return mterm_rect<T1>(f, f0, m);
  }

  template <typename T1, typename F1>
  static T1 mlist_rect(T1 f, F1 &&f0, const mlist &m) {
    if (std::holds_alternative<typename mlist::MNil>(m.v())) {
      return f;
    } else {
      const auto &[a0, a1] = std::get<typename mlist::MCons>(m.v());
      return f0(*a0, *a1, mlist_rect<T1>(std::move(f), f0, *a1));
    }
  }

  template <typename T1, typename F1>
  static T1 mlist_rec(T1 f, F1 &&f0, const mlist &m) {
    return mlist_rect<T1>(std::move(f), f0, m);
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

  template <typename T1> static T1 pick(bool b, T1 x, T1 y) {
    if (b) {
      return x;
    }
    return y;
  }

  template <typename T1> static T1 hd_or(T1 d, const List<T1> &l) {
    if (std::holds_alternative<typename List<T1>::Nil>(l.v())) {
      return d;
    } else {
      const auto &[a0, _] = std::get<typename List<T1>::Cons>(l.v());
      return a0;
    }
  }

  template <typename T1, typename F0>
    requires std::is_invocable_r_v<T1, F0 &, T1> &&
             std::is_invocable_r_v<T1, F0 &, const T1 &>
  static T1 twice(F0 &&f, const T1 &x) {
    return f(f(x));
  }

  template <typename T1> static T1 nth_or(const List<T1> &l, uint64_t n, T1 d) {
    return ListDef::template nth<T1>(n, l, std::move(d));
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

    template <typename CraneU> operator box<CraneU>() const {
      return {[&]() -> CraneU {
        if constexpr (crane_convertible<CraneU, const A &>) {
          return crane_convert<CraneU>(a0);
        } else {
          throw std::logic_error("unreachable: inactive constructor field at "
                                 "this instantiation");
        }
      }()};
    }

    // CREATORS
    static box<A> box0(A a0) { return {std::move(a0)}; }

    template <typename F0>
      requires std::is_invocable_r_v<uint64_t, F0 &, const A &>
    uint64_t ob_box(F0 &&f) const {
      const auto &[a0] = *this;
      return f(a0) + 2;
    }

    template <typename T1, typename F0> T1 box_rec(F0 &&f) const {
      return this->template box_rect<T1>(f);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const A &>
    T1 box_rect(F0 &&f) const {
      const auto &[a0] = *this;
      return f(a0);
    }
  };

  template <typename A> struct two {
    // DATA
    A a0;
    A a1;

    // ACCESSORS
    two<A> clone() const { return {a0, a1}; }

    template <typename CraneU> operator two<CraneU>() const {
      return {[&]() -> CraneU {
                if constexpr (crane_convertible<CraneU, const A &>) {
                  return crane_convert<CraneU>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }(),
              [&]() -> CraneU {
                if constexpr (crane_convertible<CraneU, const A &>) {
                  return crane_convert<CraneU>(a1);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
    }

    // CREATORS
    static two<A> two0(A a0, A a1) { return {std::move(a0), std::move(a1)}; }

    template <typename F0>
      requires std::is_invocable_r_v<uint64_t, F0 &, const A &>
    uint64_t ob_two(F0 &&f) const {
      const auto &[a0, a1] = *this;
      auto _once1 = f(a0) * 5 + f(a1);
      return _once1 % UINT64_C(10007);
    }

    template <typename T1, typename F0> T1 two_rec(F0 &&f) const {
      return this->template two_rect<T1>(f);
    }

    template <typename T1, typename F0>
      requires std::is_invocable_r_v<T1, F0 &, const A &, const A &>
    T1 two_rect(F0 &&f) const {
      const auto &[a1, a2] = *this;
      return f(a1, a2);
    }
  };

  static uint64_t b2n(bool b);

  template <typename T1, typename F0>
  static uint64_t ob_option(F0 &&f, const std::optional<T1> &o) {
    if (o.has_value()) {
      const T1 &x = *o;
      return (f(x) + 1);
    } else {
      return 0;
    }
  }

  template <typename T1>
  static uint64_t ob_list(std::type_identity_t<crane::fn<uint64_t(T1)>> f,
                          const List<T1> &l) {
    return l.template fold_left<uint64_t>(
        [=, f = std::move(f)](uint64_t a, const T1 &x) {
          auto _once1 = a * 3 + f(x) + 1;
          return _once1 % UINT64_C(10007);
        },
        UINT64_C(1));
  }

  template <typename f, typename g> using ntr = crane::fn<g(f)>;

  template <typename T1, typename T2, typename T3, typename T4, typename F0,
            typename F1>
  static crane::rebind_t<T3, T4> compose_nt(F0 &&a, F1 &&b,
                                            crane::rebind_t<T1, T4> x) {
    return b(std::type_identity<T4>{},
             a(std::type_identity<T4>{}, std::move(x)));
  }

  template <typename T1, typename T2, typename T3, typename F0>
  static List<crane::rebind_t<T2, T3>>
  lift_list(F0 &&h, const List<crane::rebind_t<T1, T3>> &l) {
    return l.template map<crane::rebind_t<T2, T3>>(
        std::bind_front(h, std::type_identity<T3>{}));
  }

  template <typename F, typename G> struct ntbox {
    crane::fn<G(F)> run_nt;

    // ACCESSORS
    template <typename CraneU0, typename CraneU1>
    operator ntbox<CraneU0, CraneU1>() const {
      return {crane_convert<crane::fn<CraneU1(CraneU0)>>(run_nt)};
    }
  };

  template <typename T1, typename T2, typename T3>
  static crane::rebind_t<T2, T3> run_nt(const ntbox<T1, T2> &n,
                                        crane::rebind_t<T1, T3> x) {
    return crane_container_cast<crane::rebind_t<T2, T3>>(
        n.run_nt(crane_container_cast<T1>(std::move(x))));
  }

  template <typename T1> static std::optional<T1> nt3(std::optional<T1> a) {
    return a;
  }

  template <typename F0> static uint64_t use_option_option(F0 &&h) {
    auto _once1 =
        ob_list<std::optional<List<uint64_t>>>(
            [](std::optional<List<uint64_t>> _x0) -> uint64_t {
              return ob_option<List<uint64_t>>(
                  [](const List<uint64_t> &l) {
                    return l.template fold_left<uint64_t>(
                        [](uint64_t _x0,
                           uint64_t _x1) -> uint64_t { return _x0 + _x1; },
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
              std::make_optional<uint64_t>(UINT64_C(1))));
    return _once1 % UINT64_C(10007);
  }

  static inline const uint64_t t_1 = []() {
    return List<crane::fn<std::optional<crane::obj>(std::optional<crane::obj>)>>::cons(
        [](auto &&a0) -> decltype(auto) {
          return nt3<crane::obj>(std::forward<decltype(a0)>(a0));
        },
        List<crane::fn<std::optional<crane::obj>(std::optional<crane::obj>)>>::cons(
            [](auto &&a0) -> decltype(auto) {
              return nt3<crane::obj>(std::forward<decltype(a0)>(a0));
            },
            List<
                crane::fn<std::optional<crane::obj>(std::optional<crane::obj>)>>::cons(
                [](auto &&a0) -> decltype(auto) {
                  return nt3<crane::obj>(std::forward<decltype(a0)>(a0));
                },
                List<crane::fn<
                    std::optional<crane::obj>(std::optional<crane::obj>)>>::nil())))
               .template fold_left<uint64_t>(
        [](uint64_t acc, const auto &h) {
          auto _once1 =
              acc * 5 + use_option_option([=]<typename X>(
                            std::type_identity<X>,
                            const std::optional<X> &x0_) -> std::optional<X> {
                          return crane_convert<std::optional<X>>(h(x0_));
                        });
          return _once1 % UINT64_C(10007);
        },
        UINT64_C(0)) %
           UINT64_C(10007);
  }();
};

template <typename T1>
T1 ListDef::nth(uint64_t n, const List<T1> &l, T1 default0) {
  if (n <= 0) {
    if (std::holds_alternative<typename List<T1>::Nil>(l.v())) {
      return default0;
    } else {
      const auto &[a0, _] = std::get<typename List<T1>::Cons>(l.v());
      return a0;
    }
  } else {
    uint64_t m = n - 1;
    if (std::holds_alternative<typename List<T1>::Nil>(l.v())) {
      return default0;
    } else {
      const auto &[_, a10] = std::get<typename List<T1>::Cons>(l.v());
      return ListDef::template nth<T1>(m, *a10, std::move(default0));
    }
  }
}
