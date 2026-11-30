#pragma once
/// @file

#include "crane_fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat;
template <typename A> struct List;
struct Tree;
struct Branch;

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O.
/// Numbers in nat can be denoted using a decimal notation;
/// e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(crane::shared_child_slot<Nat> a0) { return Nat(S{a0.take()}); }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        auto _cell = typename Nat::S(nullptr);
        Nat &_node =
            (_write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename Nat::S>(_node.v_mut()).a0;
        _loop_self = crane_raw(a0);
        continue;
      }
    }
    return std::move(*_root);
  }
};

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
};

struct tree;
struct branch;

/// A mutual inductive group whose cycle runs through a container.
///
/// tree holds its children as a `list branch`, and branch holds a tree
/// back.  Neither struct can be written whole before the other: `Tree::leaf`
/// takes a `List<Branch>` by value, which instantiates `List<Branch>` and so
/// needs `Branch` complete, while `Branch::branch0` takes a `Tree` by value
/// and needs `Tree` complete.  The members that cross the cycle are written
/// after the whole group, which is the order that exists.
///
/// The group is at the top level on purpose: inside a module a nested class's
/// member bodies are only compiled once the enclosing class is complete, so
/// the cycle would not bite.
///
/// Reported as bug \#130.
struct Tree {
  // TYPES
  struct Leaf {
    std::shared_ptr<List<Branch>> a0;
  };

  using variant_t = std::variant<Leaf>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Tree() {}

  explicit Tree(Leaf _v) : v_(std::move(_v)) {}

  static Tree leaf(List<Branch> a0);

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  Nat tree_size() const;
};

struct Branch {
  // TYPES
  struct Branch0 {
    Nat a0;
    std::shared_ptr<Tree> a1;
  };

  using variant_t = std::variant<Branch0>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Branch() {}

  explicit Branch(Branch0 _v) : v_(std::move(_v)) {}

  static Branch branch0(Nat a0, Tree a1);
  // MANIPULATORS
  ~Branch();
  Branch(const Branch &) = default;
  Branch &operator=(const Branch &) = default;
  Branch(Branch &&) = default;
  Branch &operator=(Branch &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  Nat branch_size() const;
};

inline Tree Tree::leaf(List<Branch> a0) {
  return Tree(Leaf{std::make_shared<List<Branch>>(std::move(a0))});
}

inline Nat Tree::tree_size() const {
  const auto &[a0] = std::get<typename Tree::Leaf>(this->v());
  Nat _tmp3;
  auto branches_size_impl =
      [](auto &_self_branches_size, const List<Branch> &l) -> Nat {
        if (std::holds_alternative<typename List<Branch>::Nil>(l.v())) {
          return Nat::o();
        } else {
          const auto &[a00, a10] = std::get<typename List<Branch>::Cons>(l.v());
          return a00.branch_size().add(
              _self_branches_size(_self_branches_size, *a10));
        }
      };
  auto branches_size = [&](const List<Branch> &l) -> Nat {
    return branches_size_impl(branches_size_impl, l);
  };
  _tmp3 = branches_size(*a0);
  return Nat::s(std::move(_tmp3));
}

inline Branch Branch::branch0(Nat a0, Tree a1) {
  return Branch(Branch0{std::move(a0), std::make_shared<Tree>(std::move(a1))});
}

inline Branch::~Branch() {
  // Release the children this node alone owns in a loop, not recursively, so a
  // deep value cannot overflow the stack.
  crane::small_vector<crane::obj> _stack = {};
  auto _drain_self = [&](variant_t &_v) {
    if (auto *_alt = std::get_if<Branch0>(&_v)) {
      if (_alt->a1 && _alt->a1.use_count() == 1) {
        _stack.push_back(std::move(_alt->a1));
      }
    }
  };
  _drain_self(v_mut());
  while (!_stack.empty()) {
    auto _cur = std::move(_stack.back());
    _stack.pop_back();
    if (auto *_sp = crane::any_cast<std::shared_ptr<Branch>>(&_cur)) {
      if (*_sp && (*_sp).use_count() == 1) {
        std::atomic_thread_fence(std::memory_order_acquire);
        _drain_self((*_sp)->v_mut());
      }
    } else {
      if (auto *_sp = crane::any_cast<std::shared_ptr<Tree>>(&_cur)) {
        if (*_sp && (*_sp).use_count() == 1) {
          auto &_pv = (*_sp)->v_mut();
          if (auto *_alt = std::get_if<typename Tree::Leaf>(&_pv)) {
            if (_alt->a0 && _alt->a0.use_count() == 1) {
              std::atomic_thread_fence(std::memory_order_acquire);
              auto _lp = _alt->a0.get();
              while (
                  std::holds_alternative<typename List<Branch>::Cons>(_lp->v())) {
                auto &_lc = std::get<typename List<Branch>::Cons>(_lp->v_mut());
                _stack.push_back(std::make_shared<Branch>(std::move(_lc.a)));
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
        }
      }
    }
  }
}

inline Nat Branch::branch_size() const {
  const auto &[_, a1] = std::get<typename Branch::Branch0>(this->v());
  return Nat::s(a1->tree_size());
}
