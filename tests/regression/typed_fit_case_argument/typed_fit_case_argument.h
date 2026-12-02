#pragma once
/// @file
/// Found by Ephyra round 24, fixed. A case expression (an `if` or a `match`)
/// passed as an argument, or applied as a callee, is lowered to an immediately
/// invoked lambda (printed as a conditional expression), and the typed-fit
/// check under `CRANE_CHECK_IR` put each branch's value in the slot of the
/// return type of the enclosing function -- the method's, the local fixpoint's,
/// the constructor's caller -- rather than in the lambda's own. The C++ was
/// right; extraction failed. The branches now return to the lambda's own result
/// (`Match.iife_return`), and the lambda as a whole is checked at the argument.
///
/// - `via_method`: `sz (if b then Leaf else Node Leaf 0 Leaf)`, a type class
/// method; was "a value of type tree put in a slot of type nat".
/// - `via_local_fix`: a local `fix` applied to a `match`; was "list bool put in
/// a slot of type list (nat -\> nat)".
/// - `via_record`: a record constructor with a `match` field; was "list nat put
/// in a slot of type r3".
/// - `via_eta_fix`: a local `fix` returning `nat -> nat` whose body is a
/// `match` of closures, eta-extended so the `match` is applied to the extra
/// argument; was "closure put in a slot of type nat".
///
/// Expected: extracts under `CRANE_CHECK_IR`; `via_method true = 1`,
/// `via_method false = 2`, `via_local_fix 0 = 0`, `rb (via_record []) = []`,
/// `rb (via_record [true]) = [1]`, `via_eta = 3`.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <string>
#include <string_view>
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

template <typename I, typename A>
concept Sz = requires {
  { I::sz(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};

struct TypedFitCaseArgument {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree> l;
      uint64_t v_1;
      std::shared_ptr<tree> r;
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

    static tree node(crane::shared_child_slot<tree> l, uint64_t v_1,
                     crane::shared_child_slot<tree> r) {
      return tree(Node{l.take(), v_1, r.take()});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->l && _alt->l.use_count() == 1) ||
              (_alt->r && _alt->r.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->l && _alt->l.use_count() == 1) {
            _stack.push_back(std::move(_alt->l));
          }
          if (_alt->r && _alt->r.use_count() == 1) {
            _stack.push_back(std::move(_alt->r));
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
  static P tree_rect(P f, F1 &&f0, const tree &t) {
    if (std::holds_alternative<tree::Leaf>(t.v())) {
      return f;
    } else {
      const auto &[l, v, r] = std::get<tree::Node>(t.v());
      return f0(*l, tree_rect<P>(f, f0, *l), v, *r, tree_rect<P>(f, f0, *r));
    }
  }

  template <typename P, typename F1>
  static P tree_rec(P f, F1 &&f0, const tree &t) {
    return tree_rect<P>(std::move(f), f0, t);
  }

  struct sz_tree {
    static uint64_t sz(tree t) {
      if (std::holds_alternative<tree::Leaf>(t.v_mut())) {
        return 1;
      } else {
        return 2;
      }
    }
  };

  static_assert(Sz<sz_tree, tree>);
  static uint64_t via_method(bool b);
  static uint64_t via_local_fix(uint64_t n);

  struct r3 {
    uint64_t ra;
    List<uint64_t> rb;
    bool rc;
  };

  static r3 via_record(const List<bool> &l);
  static uint64_t via_record_len(const List<bool> &l);
  static inline const uint64_t via_eta = []() {
    return []() {
      crane::fn<uint64_t(uint64_t)> cf;
      crane::fn<
          uint64_t(List<std::string>, crane::fn<uint64_t(uint64_t)>,
                   uint64_t)> go =
          [](const List<std::string> &l,
             const crane::fn<uint64_t(uint64_t)> &acc, uint64_t x) {
            return (std::holds_alternative<List<std::string>::Nil>(l.v())
                        ? crane::fn<uint64_t(uint64_t)>(
                              [](uint64_t) { return UINT64_C(0); })
                        : crane::fn<uint64_t(uint64_t)>(acc))(x);
          };
      cf = [=, go = std::move(go)](uint64_t _pa0) {
        return go(
            List<std::string>::cons("a", List<std::string>::nil()),
            [](uint64_t x) { return x; },
            _pa0);
      };
      return cf(UINT64_C(1)) + cf(UINT64_C(2));
    }();
  }();
  static uint64_t plain_f(const tree &t);
  static uint64_t plain(bool b);
};
