#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <type_traits>
#include <utility>
#include <variant>

struct HigherKinded {
  template <template <typename> class F, typename A, typename G, typename H,
            typename B = std::invoke_result_t<H &, A &>>
  static F<B> hk_map(G &&map_f, H &&f, F<A> x) {
    return map_f(std::type_identity<A>{}, std::type_identity<B>{}, f,
                 std::move(x));
  }

  template <typename A> struct Tree {
    // TYPES
    struct Leaf {
      A a0;
    };

    struct Branch {
      std::shared_ptr<Tree<A>> a0;
      std::shared_ptr<Tree<A>> a1;
    };

    using variant_t = std::variant<Leaf, Branch>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Tree() {}

    explicit Tree(Leaf _v) : v_(std::move(_v)) {}

    explicit Tree(Branch _v) : v_(std::move(_v)) {}

    static Tree<A> leaf(A a0) { return Tree<A>(Leaf{std::move(a0)}); }

    static Tree<A> branch(crane::shared_child_slot<Tree<A>> a0,
                          crane::shared_child_slot<Tree<A>> a1) {
      return Tree<A>(Branch{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~Tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Branch>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<Tree<A>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Branch>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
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

    Tree(const Tree &) = default;
    Tree &operator=(const Tree &) = default;
    Tree(Tree &&) = default;
    Tree &operator=(Tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const A &>
  static P Tree_rect(F &&leaf, G &&branch, const Tree<A> &t) {
    if (std::holds_alternative<typename Tree<A>::Leaf>(t.v())) {
      const auto &[a] = std::get<typename Tree<A>::Leaf>(t.v());
      return leaf(a);
    } else {
      const auto &[t0, t1] = std::get<typename Tree<A>::Branch>(t.v());
      return branch(*t0, Tree_rect<A, P>(leaf, branch, *t0), *t1,
                    Tree_rect<A, P>(leaf, branch, *t1));
    }
  }

  template <typename A, typename P, typename F, typename G>
  static P Tree_rec(F &&leaf, G &&branch, const Tree<A> &t) {
    return Tree_rect<A, P>(leaf, branch, t);
  }

  template <typename A, typename B, typename F>
    requires std::is_invocable_r_v<B, F &, const A &>
  static Tree<B> tree_map(F &&f, const Tree<A> &t) {
    if (std::holds_alternative<typename Tree<A>::Leaf>(t.v())) {
      const auto &[x] = std::get<typename Tree<A>::Leaf>(t.v());
      return Tree<B>::leaf(f(x));
    } else {
      const auto &[l, r] = std::get<typename Tree<A>::Branch>(t.v());
      return Tree<B>::branch(tree_map<A, B>(f, *l), tree_map<A, B>(f, *r));
    }
  }

  template <typename A, typename B, typename F, typename G>
    requires std::is_invocable_r_v<B, F &, const A &> &&
             std::is_invocable_r_v<B, G &, B, B>
  static B tree_fold(F &&leaf_f, G &&branch_f, const Tree<A> &t) {
    if (std::holds_alternative<typename Tree<A>::Leaf>(t.v())) {
      const auto &[x] = std::get<typename Tree<A>::Leaf>(t.v());
      return leaf_f(x);
    } else {
      const auto &[l, r] = std::get<typename Tree<A>::Branch>(t.v());
      return branch_f(tree_fold<A, B>(leaf_f, branch_f, *l),
                      tree_fold<A, B>(leaf_f, branch_f, *r));
    }
  }

  static uint64_t tree_sum(const Tree<uint64_t> &t);

  template <typename A> static uint64_t tree_size(const Tree<A> &t) {
    return tree_fold<A, uint64_t>(
        [](A) { return UINT64_C(1); },
        [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
        t);
  }

  template <typename A, typename B, typename F>
  static std::optional<B> map_option(F &&f, const std::optional<A> &o) {
    if (o.has_value()) {
      const A &x = *o;
      return std::make_optional<B>(f(x));
    }
    return std::optional<B>();
  }

  static inline const Tree<uint64_t> test_tree = Tree<uint64_t>::branch(
      Tree<uint64_t>::leaf(1),
      Tree<uint64_t>::branch(Tree<uint64_t>::leaf(2), Tree<uint64_t>::leaf(3)));
  static inline const uint64_t test_tree_sum = tree_sum(test_tree);
  static inline const uint64_t test_tree_size = tree_size<uint64_t>(test_tree);
  static inline const Tree<uint64_t> test_tree_map =
      tree_map<uint64_t, uint64_t>([](uint64_t n) { return n * 2; }, test_tree);
  static inline const std::optional<uint64_t> test_hk_option =
      hk_map<std::optional, uint64_t>(
          []<typename A,
          typename B>(std::type_identity<A>, std::type_identity<B>,
                      const std::type_identity_t<crane::fn<B(A)>> &f,
                      const std::optional<A> &o) -> std::optional<B> {
            return map_option<A, B>(f, o);
          },
          [](uint64_t n) { return n + 1; },
          std::make_optional<uint64_t>(UINT64_C(5)));
  static inline const Tree<uint64_t> test_hk_tree = hk_map<Tree, uint64_t>(
      []<typename A,
      typename B>(std::type_identity<A>, std::type_identity<B>,
                  const std::type_identity_t<crane::fn<B(A)>> &f,
                  const Tree<A> &t) -> Tree<B> { return tree_map<A, B>(f, t); },
      [](uint64_t n) { return n + 10; },
      test_tree);
};
