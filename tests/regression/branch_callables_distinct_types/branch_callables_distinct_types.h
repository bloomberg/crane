#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <concepts>
#include <cstdint>
#include <memory>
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
};

/// Found by Ephyra (https://github.com/datadog-labs/ephyra) differential
/// testing of Crane: a generated program, shrunk by ephyra and reduced by hand.
///
/// Two branches producing function values of different C++ types, with no
/// common type spelled for the result (the pair-of-lambdas form in
/// branch_pairs_of_lambdas is fixed):
/// - `t`: in a `fold_left` step, one branch returns a composed let-lambda, the
/// other a plain lambda: "return type '(lambda ...)' must match previous return
/// type '(lambda ...)'".
/// - `u`: a class method (`sz`) in one `if` branch and a lambda from a match in
/// the other, as a constructor argument: "incompatible operand types ('uint64_t
/// (uint64_t)' and '(lambda ...)')".

template <typename I, typename A>
concept Sz = requires {
  { I::sz(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};

struct BranchCallablesDistinctTypes {
  struct pt {
    uint64_t px;
    bool py;
  };

  static inline const uint64_t t = []() {
    crane::fn<pt(uint64_t)> w = [](uint64_t) -> pt {
      if (!(true)) {
        return pt{1, true};
      } else {
        return pt{2, true};
      }
    };
    return w(UINT64_C(0)).px + w(UINT64_C(3)).px;
  }();

  struct sz_nat {
    static constexpr uint64_t sz(uint64_t n) { return n; }
  };

  static_assert(Sz<sz_nat, uint64_t>);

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
  };

  template <typename A, typename P, typename F>
  static P ptree_rect(P pLeaf, F &&pNode, const ptree<A> &p) {
    if (std::holds_alternative<typename ptree<A>::PLeaf>(p.v())) {
      return pLeaf;
    }
    const auto &[p0, a, p1] = std::get<typename ptree<A>::PNode>(p.v());
    return pNode(*p0, ptree_rect<A, P>(pLeaf, pNode, *p0), a, *p1,
                 ptree_rect<A, P>(pLeaf, pNode, *p1));
  }

  template <typename A, typename P, typename F>
  static P ptree_rec(P pLeaf, F &&pNode, const ptree<A> &p) {
    return ptree_rect<A, P>(std::move(pLeaf), pNode, p);
  }

  static ptree<crane::fn<uint64_t(uint64_t)>> f(bool b, List<uint64_t> l);
  static inline const uint64_t u = []() {
    auto &&_sv = f(false, List<uint64_t>::cons(1, List<uint64_t>::nil()));
    if (std::holds_alternative<ptree<crane::fn<uint64_t(uint64_t)>>::PLeaf>(
            _sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[_, g, _] =
          std::get<ptree<crane::fn<uint64_t(uint64_t)>>::PNode>(_sv.v());
      return g(UINT64_C(7));
    }
  }() + []() {
    auto &&_sv0 = f(true, List<uint64_t>::nil());
    if (std::holds_alternative<ptree<crane::fn<uint64_t(uint64_t)>>::PLeaf>(
            _sv0.v())) {
      return UINT64_C(0);
    } else {
      const auto &[_, g, _] =
          std::get<ptree<crane::fn<uint64_t(uint64_t)>>::PNode>(_sv0.v());
      return g(UINT64_C(7));
    }
  }();
};
