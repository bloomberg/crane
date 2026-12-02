#pragma once
/// @file
/// Found by Ephyra round 23. `Crane Bake` of a `PrimArray.array` whose elements
/// are, or hold, inductive nodes (`Mapping.Std`: a `persistent_array` of
/// `List`, of a user inductive, of an option of one, of an array of them).
/// Expected: baked, `total = 2 + 3 + 9 + 0 + 4 + 3 = 21`. Fixed: the bake
/// driver failed: `lists` and `nodes` with "crane::bake: a node named before it
/// is written", `leaves` with "crane::bake: a null pointer in the value",
/// `make 2 []` with exit code 118 and no message. The image writer tells nodes
/// apart by address and keeps a pointer to each node it has still to write, but
/// it walked a `persistent_array` through `get`, which returns a copy: the
/// pointer dangled, and the row was written under the copy's address, not the
/// one `put` looked up. It now walks the array in place
/// (`persistent_array::ref`); every other container hook (optional, pair,
/// tuple, sequence, shared array, handle) already walked by reference.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <optional>
#include <persistent_array.h>
#include <utility>
#include <variant>

#include "crane_bake.h"
extern const crane::bake::image crane_baked_nodes_fb0a63562a10;
extern const crane::bake::image crane_baked_lists_04054c02b2fe;
extern const crane::bake::image crane_baked_opts_13fb0669e0ad;
extern const crane::bake::image crane_baked_empties_807f3bd534db;
extern const crane::bake::image crane_baked_nested_42e6117f3d38;
extern const crane::bake::image crane_baked_leaves_749bec28618a;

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

struct BakeArrayOfNodes {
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
  static P tree_rect(P f, F1 &&f0, const tree &t) {
    if (std::holds_alternative<tree::Leaf>(t.v())) {
      return f;
    } else {
      const auto &[t0, n, t1] = std::get<tree::Node>(t.v());
      return f0(*t0, tree_rect<P>(f, f0, *t0), n, *t1,
                tree_rect<P>(f, f0, *t1));
    }
  }

  template <typename P, typename F1>
  static P tree_rec(P f, F1 &&f0, const tree &t) {
    return tree_rect<P>(std::move(f), f0, t);
  }

  static inline const persistent_array<List<uint64_t>> lists =
      crane::bake::read<persistent_array<List<uint64_t>>>(
          crane_baked_lists_04054c02b2fe);
  static inline const persistent_array<tree> nodes =
      crane::bake::read<persistent_array<tree>>(crane_baked_nodes_fb0a63562a10);
  static inline const persistent_array<tree> leaves = crane::bake::read<
      persistent_array<tree>>(crane_baked_leaves_749bec28618a);
  static inline const persistent_array<List<uint64_t>> empties =
      crane::bake::read<persistent_array<List<uint64_t>>>(
          crane_baked_empties_807f3bd534db);
  static inline const persistent_array<std::optional<tree>> opts =
      crane::bake::read<persistent_array<std::optional<tree>>>(
          crane_baked_opts_13fb0669e0ad);
  static inline const persistent_array<persistent_array<tree>> nested =
      crane::bake::read<persistent_array<persistent_array<tree>>>(
          crane_baked_nested_42e6117f3d38);
  static uint64_t root(const tree &t);
  static inline const uint64_t total =
      lists.get(INT64_C(1)).length() + root(nodes.get(INT64_C(0))) +
      root(leaves.get(INT64_C(1))) + empties.get(INT64_C(2)).length() +
      []() -> uint64_t {
        auto _cs = opts.get(INT64_C(1));
        if (_cs.has_value()) {
          const tree &t = *_cs;
          return root(t);
        } else {
          return 0;
        }
      }() + root((nested.get(INT64_C(1))).get(INT64_C(0)));
};
