#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstddef>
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
};

/// Definition of ascii character as a 8 bits constructor
struct Ascii {
  // DATA
  bool a0;
  bool a1;
  bool a2;
  bool a3;
  bool a4;
  bool a5;
  bool a6;
  bool a7;

  // ACCESSORS
  Ascii clone() const { return {a0, a1, a2, a3, a4, a5, a6, a7}; }

  // CREATORS
  static Ascii ascii0(bool a0, bool a1, bool a2, bool a3, bool a4, bool a5,
                      bool a6, bool a7) {
    return {a0, a1, a2, a3, a4, a5, a6, a7};
  }
};

/// Implementation of string as list of ascii characters
struct String {
  // TYPES
  struct EmptyString {};

  struct String0 {
    Ascii a0;
    std::shared_ptr<String> a1;
  };

  using variant_t = std::variant<EmptyString, String0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  String() {}

  explicit String(EmptyString _v) : v_(_v) {}

  explicit String(String0 _v) : v_(std::move(_v)) {}

  static String emptystring() { return String(EmptyString{}); }

  static String string0(Ascii a0, crane::shared_child_slot<String> a1) {
    return String(String0{std::move(a0), a1.take()});
  }

  // MANIPULATORS
  ~String() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<String> {
      if (auto *_alt = std::get_if<String0>(&_v)) {
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a1);
        }
      }
      return nullptr;
    };
    std::shared_ptr<String> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  String(const String &) = default;
  String &operator=(const String &) = default;
  String(String &&) = default;
  String &operator=(String &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: a generated program, shrunk by ephyra and reduced by hand.
///
/// Match branches producing two-argument function values, one a curried lambda,
/// the other a composed let-lambda
/// (<tt>let cf \.\. in let cg \.\. in fun c =\> cf (cg c)</tt>), bound by a
/// beta-redex: the C++ declares the variable at one branch's type and assigns
/// the other ("no viable overloaded '='"). Remaining after d7cf5aaae (common
/// crane::fn type for joined callables). A match's branches now carry the slot
/// into their tails, so the lambda knows the Core type backing the
/// two-parameter function it is written against, and takes the parameter its
/// body leaves to a partial application.

template <typename I, typename A>
concept Sz = requires {
  { I::sz(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};

struct BranchCallablesCurriedJoin {
  struct pt {
    uint64_t px;
    bool py;
  };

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

    uint64_t tree_obs() const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tree_obs.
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
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = 1;
          } else {
            const auto &[l, v, r] = std::get<tree::Node>(_sv.v());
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
          auto _once1 = tree_obs_result * UINT64_C(7) + v + _result * 3;
          _result = _once1 % UINT64_C(10007);
        }
      }
      return _result;
    }

    tree tins(uint64_t n) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tins.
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
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = tree::node(tree::leaf(), n, tree::leaf());
          } else {
            const auto &[l, v, r] = std::get<tree::Node>(_sv.v());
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

    template <typename P, typename F1> P tree_rec(P f, F1 &&f0) const {
      return this->template tree_rect<P>(std::move(f), f0);
    }

    template <typename P, typename F1> P tree_rect(P f, F1 &&f0) const {
      const tree *_self = this;

      // Explicit stack for the non-tail recursion of tree_rect.
      struct _call {
        const tree *_self;
      };

      struct _after_first_tree_rect {
        std::shared_ptr<tree> t1;
        uint64_t n;
        const tree *t3;
      };

      struct _after_second_tree_rect {
        std::shared_ptr<tree> t1;
        uint64_t n;
        const tree *t3;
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
          auto &&_sv = *_self;
          if (std::holds_alternative<tree::Leaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[t1, n, t3] = std::get<tree::Node>(_sv.v());
            _stack.emplace_back(_after_first_tree_rect{t1, n, t3.get()});
            _stack.emplace_back(_call{t1.get()});
          }
        } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
          auto [t1, n, t3_ptr] =
              std::move(std::get<_after_first_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t3 = *t3_ptr;
          _stack.emplace_back(_after_second_tree_rect{std::move(t1), n, &t3,
                                                      std::move(_result)});
          _stack.emplace_back(_call{t3_ptr});
        } else {
          auto [t1, n, t3_ptr, tree_rect_result] =
              std::move(std::get<_after_second_tree_rect>(_popped));
          _stack.pop_back();
          const tree &t3 = *t3_ptr;
          _result =
              f0(*t1, std::move(tree_rect_result), n, t3, std::move(_result));
        }
      }
      return _result;
    }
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

  template <typename SzI, typename T1>
    requires Sz<SzI, T1>
  struct sz_list {
    static uint64_t sz(List<T1> l) {
      return l.template fold_left<uint64_t>(
          [=](uint64_t a, const T1 &x) {
            auto _once1 = a + SzI::sz(x);
            return _once1 % UINT64_C(10007);
          },
          UINT64_C(0));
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
                  a0 ? std::make_shared<ptree<A>>(crane_convert<ptree<A>>(*a0))
                     : nullptr,
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const CraneU &>) {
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

    template <typename T1, typename F1> T1 ptree_rec(T1 f, F1 &&f0) const {
      return this->template ptree_rect<T1>(std::move(f), f0);
    }

    template <typename T1, typename F1> T1 ptree_rect(T1 f, F1 &&f0) const {
      const ptree<A> *_self = this;

      // Explicit stack for the non-tail recursion of ptree_rect.
      struct _call {
        const ptree<A> *_self;
      };

      struct _after_first_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A y;
        const ptree<A> *p1;
      };

      struct _after_second_ptree_rect {
        std::shared_ptr<ptree<A>> p0;
        A y;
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
          auto &&_sv = *_self;
          if (std::holds_alternative<typename ptree<A>::PLeaf>(_sv.v())) {
            _result = f;
          } else {
            const auto &[p0, y, p1] =
                std::get<typename ptree<A>::PNode>(_sv.v());
            _stack.emplace_back(_after_first_ptree_rect{p0, y, p1.get()});
            _stack.emplace_back(_call{p0.get()});
          }
        } else if (std::holds_alternative<_after_first_ptree_rect>(_popped)) {
          auto [p0, y, p1_ptr] =
              std::move(std::get<_after_first_ptree_rect>(_popped));
          _stack.pop_back();
          const ptree<A> &p1 = *p1_ptr;
          _stack.emplace_back(_after_second_ptree_rect{
              std::move(p0), std::move(y), &p1, std::move(_result)});
          _stack.emplace_back(_call{p1_ptr});
        } else {
          auto [p0, y, p1_ptr, ptree_rect_result] =
              std::move(std::get<_after_second_ptree_rect>(_popped));
          _stack.pop_back();
          const ptree<A> &p1 = *p1_ptr;
          _result =
              f0(*p0, std::move(ptree_rect_result), y, p1, std::move(_result));
        }
      }
      return _result;
    }
  };

  static uint64_t t(const List<uint64_t> &l);
  /// The same join as a `fold_left` step's result: the accumulator passes
  /// through `fold_left`'s type variable, so the step returns its curried
  /// spelling, and so do both branches.
  static uint64_t t2(const List<uint64_t> &l);
  /// Round-8 variants: the join at list types; a class method as a curried
  /// result; a callable inside a pair; a let-wrapped composition passed for a
  /// local fixpoint's function parameter.
  static inline const uint64_t v1 = []() -> uint64_t {
    auto _cs = sz_list<sz_tree, tree>::sz(List<tree>::nil());
    if (_cs == 0) {
      return 0;
    } else {
      crane::fn<uint64_t(List<tree>, uint64_t)> cf =
          [](const List<tree> &, uint64_t) { return UINT64_C(0); };
      crane::fn<List<tree>(List<uint64_t>)> cg = [](const List<uint64_t> &) {
        return List<tree>::cons(tree::leaf(), List<tree>::nil());
      };
      List<uint64_t> c =
          List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil());
      return cf(cg(std::move(c)), UINT64_C(2));
    }
  }();
  static inline const uint64_t v2 = []() -> uint64_t {
    auto _cs = sz_list<sz_tree, tree>::sz(List<tree>::nil());
    if (_cs == 0) {
      List<uint64_t> y =
          List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil());
      if (std::holds_alternative<List<uint64_t>::Nil>(y.v_mut())) {
        return sz_nat::sz(UINT64_C(2));
      } else {
        return 0;
      }
    } else {
      crane::fn<uint64_t(List<tree>, uint64_t)> cf =
          [](const List<tree> &, uint64_t) { return UINT64_C(0); };
      crane::fn<List<tree>(List<uint64_t>)> cg = [](const List<uint64_t> &) {
        return List<tree>::cons(tree::leaf(), List<tree>::nil());
      };
      List<uint64_t> c =
          List<uint64_t>::cons(UINT64_C(1), List<uint64_t>::nil());
      return cf(cg(std::move(c)), UINT64_C(2));
    }
  }();
  static uint64_t v3(std::optional<uint64_t> x);
  static uint64_t f1(const ptree<std::pair<uint64_t, uint64_t>> &_x, uint64_t x,
                     const tree &x0);
  static inline const uint64_t v4 =
      f1(ptree<std::pair<uint64_t, uint64_t>>::pleaf(), 3, tree::leaf());
  /// Round-9 variants, at `ptree bool -> bool -> string`: branches over a
  /// mapped list; the match a pair's field, invoked in place, whose return type
  /// is joined after its branches, so the lambda takes its parameters from the
  /// branch's Core type; a `fold_left` step.
  static inline const uint64_t v5 = []() {
    crane::fn<String(ptree<bool>, bool)> w = [](const ptree<bool> &, bool) {
      auto &&_sv = List<uint64_t>::nil().template map<tree>(
          [](uint64_t) { return tree::leaf(); });
      if (std::holds_alternative<List<tree>::Nil>(_sv.v())) {
        return String::emptystring();
      } else {
        return String::string0(
            Ascii::ascii0(true, false, false, false, false, true, true, false),
            String::emptystring());
      }
    };
    auto &&_sv = w(ptree<bool>::pleaf(), true);
    if (std::holds_alternative<String::EmptyString>(_sv.v())) {
      return UINT64_C(1);
    } else {
      return UINT64_C(2);
    }
  }();

  template <typename F0> static uint64_t app2(F0 &&w) {
    auto &&_sv = w(ptree<bool>::pleaf(), true);
    if (std::holds_alternative<String::EmptyString>(_sv.v())) {
      return 1;
    } else {
      return 2;
    }
  }

  static std::pair<uint64_t, crane::fn<String(ptree<bool>, bool)>>
  v10(const List<uint64_t> &l);
  static uint64_t v11(const List<uint64_t> &l);
  static uint64_t v12(const List<uint64_t> &l);
};
