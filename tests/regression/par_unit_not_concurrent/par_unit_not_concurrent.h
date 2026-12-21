#pragma once
/// @file
/// Crane bug: a unit that runs `Mapping.Std.Par` tasks is not recognised as
/// concurrent, so `Set Crane SingleThreaded`'s one global block heap stays in
/// force while `std::async` threads allocate and free from it at once.
/// `Table.unit_is_concurrent` asks whether the unit's mappings include
/// `<thread>`; `Mapping.Std.Par` includes `<future>` and spawns its threads
/// through `std::async`. Four tasks building and walking trees corrupt the
/// heap: UndefinedBehaviorSanitizer reports a misaligned load in `pool.h`, and
/// AddressSanitizer reports the corruption. `Mapping.Std.Thread` is recognised
/// (see `regression/nonatomic_rc_thread_race`).

#include "crane_variant.h"
#include "shared_block.h"
#include "shared_variant.h"
#include "small_vector.h"
#include <cstdint>
#include <future>
#include <optional>
#include <utility>
static_assert(crane::rc_is_atomic,
              "this unit runs on several threads, but a header included before "
              "it chose CRANE_NON_ATOMIC_RC");

struct ParUnitNotConcurrent {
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
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree *t;
    };

    struct _after_first_tree_rect {
      crane::shared_box<tree> t0;
      uint64_t n;
      const tree *t1;
    };

    struct _after_second_tree_rect {
      crane::shared_box<tree> t0;
      uint64_t n;
      const tree *t1;
      P tree_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_tree_rect, _after_second_tree_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (crane::holds_alternative<_call>(_popped)) {
        const tree &t = *crane::get<_call>(_popped).t;
        _stack.pop_back();
        if (crane::holds_alternative<tree::Leaf>(t.v())) {
          _result = leaf;
        } else {
          const auto &[t0, n, t1] = crane::get<tree::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{t0, n, t1.get()});
          _stack.emplace_back(_call{t0.get()});
        }
      } else if (crane::holds_alternative<_after_first_tree_rect>(_popped)) {
        const tree &t1 = *crane::get<_after_first_tree_rect>(_popped).t1;
        auto [t0, n, _] =
            std::move(crane::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(
            _after_second_tree_rect{std::move(t0), n, &t1, std::move(_result)});
        _stack.emplace_back(_call{&t1});
      } else {
        const tree &t1 = *crane::get<_after_second_tree_rect>(_popped).t1;
        auto [t0, n, _, tree_rect_result] =
            std::move(crane::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        _result =
            node(*t0, std::move(tree_rect_result), n, t1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree &t) {
    return tree_rect<P>(std::move(leaf), node, t);
  }

  static uint64_t sum(const tree &t);
  static tree mk(uint64_t n);
  static tree mirror(const tree &t);
  static uint64_t churn(uint64_t k, const tree &t);
  [[gnu::used]] static inline const tree shared = crane::immortal(mk(2000));
  static uint64_t work(uint64_t k);
  static uint64_t race(uint64_t k);
};
