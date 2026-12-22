#pragma once
/// @file
/// `Set Crane NonAtomicRc` and `SingleThreaded` in a program that uses `rec`,
/// whose header includes the runtime's \<crane_fn.h\>: the macros the flags
/// stand for are defined before every include. Next to
/// `separate_memory_flags_after_runtime_header`. Expected:
/// `crane::rc_is_atomic` is false; `t = 3`.

#define CRANE_NON_ATOMIC_RC 1
#include "crane_variant.h"
#include "rc.h"
#include "shared_variant.h"
#include <crane_fn.h>
#include <cstdint>
#include <utility>

struct MemoryFlagsAfterRuntimeHeader {
  struct tree {
    // TYPES
    struct L {};

    struct N {
      crane::shared_box<tree> l;
      uint64_t n_1;
      crane::shared_box<tree> r;
    };

    using variant_t = crane::shared_variant<L, N>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(L _v) : v_(_v) {}

    explicit tree(N _v) : v_(std::move(_v)) {}

    static tree l() { return tree(L{}); }

    static tree n(tree l, uint64_t n_1, tree r) {
      return tree(N{crane::shared_box<tree>::make(std::move(l)), n_1,
                    crane::shared_box<tree>::make(std::move(r))});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
  static P tree_rect(P l, F &&n, const tree &t0) {
    if (crane::holds_alternative<tree::L>(t0.v())) {
      return l;
    }
    const auto &[l0, n0, r] = crane::get<tree::N>(t0.v());
    return n(*l0, tree_rect<P>(l, n, *l0), n0, *r, tree_rect<P>(l, n, *r));
  }

  template <typename P, typename F>
  static P tree_rec(P l, F &&n, const tree &t0) {
    return tree_rect<P>(std::move(l), n, t0);
  }

  static uint64_t sum(const tree &t0);
  static uint64_t t();
};
