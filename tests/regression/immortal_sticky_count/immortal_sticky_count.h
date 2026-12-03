#pragma once
/// @file
/// `Set Crane NonAtomicRc` with `Set Crane SingleThreaded`: an immortal block's
/// count is sticky rather than tested -- it starts at half the range, and
/// copies and drops update it like any other count without ever bringing it to
/// zero. A global's blocks survive any number of copies and drops; a value
/// built at run time is counted and freed as before.

#include <cstdint>
#include <utility>
#define CRANE_NON_ATOMIC_RC 1
#define CRANE_SINGLE_THREADED 1
#include "crane_variant.h"
#include "rc.h"
#include "shared_variant.h"

struct ImmortalStickyCount {
  struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      crane::shared_box<tree> a0;
      uint64_t a1;
      crane::shared_box<tree> a2;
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

    static tree node(tree a0, uint64_t a1, tree a2) {
      return tree(Node{crane::shared_box<tree>::make(std::move(a0)), a1,
                       crane::shared_box<tree>::make(std::move(a2))});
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
    const auto &[t0, n, t1] = crane::get<tree::Node>(t.v());
    return node(*t0, tree_rect<P>(leaf, node, *t0), n, *t1,
                tree_rect<P>(leaf, node, *t1));
  }

  template <typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree &t) {
    return tree_rect<P>(std::move(leaf), node, t);
  }

  static tree full(uint64_t d);
  static uint64_t size(const tree &t);
  [[gnu::used]] static inline const tree table = crane::immortal(full(4));
  /// Built at run time: counted.
  static tree fresh(uint64_t d);
  /// @p n uses of the global, each a copy.
  static uint64_t sizes(uint64_t n, uint64_t acc);
};
