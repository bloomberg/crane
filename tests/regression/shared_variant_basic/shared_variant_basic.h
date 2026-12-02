#pragma once
/// @file
/// `Set Crane SharedVariant`: a recursive inductive's value is one word, its
/// alternative with fields in a counted block, and a recursive field holds the
/// value itself. A search tree is built, rebuilt along a path sharing the
/// subtrees it does not touch, and read back; a list is mapped and summed; and
/// a long list, built and measured by loops, is dropped, which must free its
/// blocks without recursing.

#include "crane_variant.h"
#include "shared_variant.h"
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>

template <typename A> struct List;

struct ListDef {
  /// seq computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
};

/// Polymorphic lists and some operations
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    crane::shared_box<List<A>> l;
  };

  using variant_t = crane::shared_variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, List<A> l) {
    return List<A>(
        Cons{std::move(a), crane::shared_box<List<A>>::make(std::move(l))});
  }

  // MANIPULATORS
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
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        return cur_a0;
      } else {
        const auto &[b, l0] = crane::get<typename List<A>::Cons>(_sv.v());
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
    crane::shared_box<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<T1>::nil();
        (_write ? *(*_write =
                        crane::shared_box<List<T1>>::make(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l0] = crane::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<T1>::Cons(f(a), nullptr);
        List<T1> &_node =
            _write ? *(*_write =
                           crane::shared_box<List<T1>>::make(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &crane::get<typename List<T1>::Cons>(_node.v_mut()).l;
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
      if (crane::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        uint64_t _result = 0;
        while (_pending != 0) {
          ++_result;
          --_pending;
        }
        return _result;
      } else {
        const auto &[_, l_] = crane::get<typename List<A>::Cons>(_sv.v());
        ++_pending;
        cur = l_.get();
      }
    }
  }
};

struct SharedVariantBasic {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      crane::shared_box<tree> a0;
      uint64_t a1;
      uint64_t a2;
      crane::shared_box<tree> a3;
    };

    using variant_t = crane::shared_variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(_v) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree leaf() { return tree(Leaf{}); }

    static tree node(tree a0, uint64_t a1, uint64_t a2, tree a3) {
      return tree(Node{crane::shared_box<tree>::make(std::move(a0)), a1, a2,
                       crane::shared_box<tree>::make(std::move(a3))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F1>
  static P tree_rect(P f, F1 &&f0, const tree &t) {
    if (crane::holds_alternative<tree::Leaf>(t.v())) {
      return f;
    } else {
      const auto &[t2, n, n0, t3] = crane::get<tree::Node>(t.v());
      return f0(*t2, tree_rect<P>(f, f0, *t2), n, n0, *t3,
                tree_rect<P>(f, f0, *t3));
    }
  }

  template <typename P, typename F1>
  static P tree_rec(P f, F1 &&f0, const tree &t) {
    return tree_rect<P>(std::move(f), f0, t);
  }

  static tree insert(uint64_t k, uint64_t v, const tree &t);
  static std::optional<uint64_t> find(uint64_t k, const tree &t);
  static uint64_t size(const tree &t);
  static inline const tree t0 = crane::immortal(List<uint64_t>::cons(
      UINT64_C(5),
      List<uint64_t>::cons(
          UINT64_C(3),
          List<uint64_t>::cons(
              UINT64_C(8),
              List<uint64_t>::cons(
                  UINT64_C(1),
                  List<uint64_t>::cons(
                      UINT64_C(4),
                      List<uint64_t>::cons(
                          UINT64_C(7), List<uint64_t>::cons(
                                           UINT64_C(9),
                                           List<uint64_t>::nil())))))))
                                                    .template fold_left<tree>(
      [](const tree &t, uint64_t k) { return insert(k, k * 10, t); },
      tree::leaf()));
  static inline const tree t1 = crane::immortal(insert(4, 44, t0));
  static inline const uint64_t tree_result = []() -> uint64_t {
    auto _cs = find(4, t0);
    if (_cs.has_value()) {
      const uint64_t &a = *_cs;
      auto _cs1 = find(4, t1);
      if (_cs1.has_value()) {
        const uint64_t &b = *_cs1;
        auto _cs2 = find(9, t1);
        if (_cs2.has_value()) {
          const uint64_t &c = *_cs2;
          return a + b + c + size(t0) + size(t1);
        } else {
          return 0;
        }
      } else {
        return 0;
      }
    } else {
      return 0;
    }
  }();
  static List<uint64_t> bump(const List<uint64_t> &l);
  static inline const uint64_t list_result =
      bump(List<uint64_t>::cons(
          UINT64_C(1),
          List<uint64_t>::cons(
              UINT64_C(2),
              List<uint64_t>::cons(UINT64_C(3),
                                   List<uint64_t>::nil()))))
          .template fold_left<uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          UINT64_C(0));
  static uint64_t long_result(uint64_t n);
};
