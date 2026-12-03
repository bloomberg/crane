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
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <type_traits>
#include <utility>

template <typename A> struct List;

struct ListDef {
  /// `seq` computes the sequence of @p len contiguous integers that starts at
  /// @p start. For instance, `seq 2 3` is `2::3::4::nil`.
  static List<uint64_t> seq(uint64_t start, uint64_t len);
};

/// Polymorphic lists and some operations.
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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = crane::get_if<Cons>(&cur->v())) {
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
    crane::shared_box<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = crane::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node = _write ? *(*_write = crane::shared_box<List<T1>>::make(
                                       std::move(_cell)))
                               : _root.emplace(std::move(_cell));
      _write = &crane::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = crane::shared_box<List<T1>>::make(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = crane::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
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

  template <typename P, typename F>
  static P tree_rect(P leaf, F &&node, const tree &t) {
    if (crane::holds_alternative<tree::Leaf>(t.v())) {
      return leaf;
    }
    const auto &[t2, n, n0, t3] = crane::get<tree::Node>(t.v());
    return node(*t2, tree_rect<P>(leaf, node, *t2), n, n0, *t3,
                tree_rect<P>(leaf, node, *t3));
  }

  template <typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree &t) {
    return tree_rect<P>(std::move(leaf), node, t);
  }

  static tree insert(uint64_t k, uint64_t v, const tree &t);
  static std::optional<uint64_t> find(uint64_t k, const tree &t);
  static uint64_t size(const tree &t);
  static inline const tree t0 = crane::immortal(
      List<uint64_t>::of({5, 3, 8, 1, 4, 7, 9}).template fold_left<tree>(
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
      bump(List<uint64_t>::of({1, 2, 3})).template fold_left<uint64_t>(
          [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
          UINT64_C(0));
  static uint64_t long_result(uint64_t n);
};
