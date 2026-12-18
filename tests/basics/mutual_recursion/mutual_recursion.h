#pragma once
/// @file
/// Test mutually recursive functions.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

struct MutualRecursion {
  static bool is_even(uint64_t n);
  static bool is_odd(uint64_t n);
  template <typename A> struct tree;
  template <typename A> struct forest;

  template <typename A> struct tree {
    // TYPES
    struct Leaf {
      A a0;
    };

    struct Node {
      std::shared_ptr<forest<A>> a0;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(std::move(_v)) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    template <typename U>
      requires crane_convertible<A, const U &>
    tree(const tree<U> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename tree<U>::Leaf>(_other.v())) {
              const auto &[a0] = std::get<typename tree<U>::Leaf>(_other.v());
              return Leaf{[&]() -> A {
                if constexpr (crane_convertible<A, const U &>) {
                  return crane_convert<A>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[a0] = std::get<typename tree<U>::Node>(_other.v());
              return Node{a0 ? std::make_shared<forest<A>>(
                                   crane_convert<forest<A>>(*a0))
                             : nullptr};
            }
          }()) {}

    static tree<A> leaf(A a0) { return tree<A>(Leaf{std::move(a0)}); }

    static tree<A> node(forest<A> a0) {
      return tree<A>(Node{std::make_shared<forest<A>>(std::move(a0))});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<tree<A>>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<forest<A>>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<typename forest<A>::Trees>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
                if (_alt->a1 && _alt->a1.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a1));
                }
              }
            }
          }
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

  template <typename A> struct forest {
    // TYPES
    struct Empty {};

    struct Trees {
      std::shared_ptr<tree<A>> a0;
      std::shared_ptr<forest<A>> a1;
    };

    using variant_t = std::variant<Empty, Trees>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    forest() {}

    explicit forest(Empty _v) : v_(_v) {}

    explicit forest(Trees _v) : v_(std::move(_v)) {}

    template <typename U>
      requires crane_convertible<A, const U &>
    forest(const forest<U> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename forest<U>::Empty>(_other.v())) {
              return Empty{};
            } else {
              const auto &[a0, a1] =
                  std::get<typename forest<U>::Trees>(_other.v());
              return Trees{
                  a0 ? std::make_shared<tree<A>>(crane_convert<tree<A>>(*a0))
                     : nullptr,
                  a1 ? std::make_shared<forest<A>>(
                           crane_convert<forest<A>>(*a1))
                     : nullptr};
            }
          }()) {}

    static forest<A> empty() { return forest<A>(Empty{}); }

    static forest<A> trees(tree<A> a0, crane::shared_child_slot<forest<A>> a1) {
      return forest<A>(
          Trees{std::make_shared<tree<A>>(std::move(a0)), a1.take()});
    }

    // MANIPULATORS
    ~forest() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Trees>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a1 && _alt->a1.use_count() == 1) {
            _stack.push_back(std::move(_alt->a1));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<forest<A>>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<tree<A>>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<typename tree<A>::Node>(&_pv)) {
                if (_alt->a0 && _alt->a0.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a0));
                }
              }
            }
          }
        }
      }
    }

    forest(const forest &) = default;
    forest &operator=(const forest &) = default;
    forest(forest &&) = default;
    forest &operator=(forest &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename A, typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const A &>
  static P tree_rect(F &&leaf, G &&node, const tree<A> &t) {
    if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
      const auto &[a] = std::get<typename tree<A>::Leaf>(t.v());
      return leaf(a);
    } else {
      const auto &[f] = std::get<typename tree<A>::Node>(t.v());
      return node(*f);
    }
  }

  template <typename A, typename P, typename F, typename G>
  static P tree_rec(F &&leaf, G &&node, const tree<A> &t) {
    return tree_rect<A, P>(leaf, node, t);
  }

  template <typename A, typename P, typename F>
  static P forest_rect(P empty, F &&trees, const forest<A> &f) {
    if (std::holds_alternative<typename forest<A>::Empty>(f.v())) {
      return empty;
    }
    const auto &[t, f0] = std::get<typename forest<A>::Trees>(f.v());
    return trees(*t, *f0, forest_rect<A, P>(std::move(empty), trees, *f0));
  }

  template <typename A, typename P, typename F>
  static P forest_rec(P empty, F &&trees, const forest<A> &f) {
    return forest_rect<A, P>(std::move(empty), trees, f);
  }

  template <typename A> static uint64_t tree_size(const tree<A> &t) {
    if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
      return 1;
    }
    const auto &[f] = std::get<typename tree<A>::Node>(t.v());
    return forest_size<A>(*f);
  }

  template <typename A> static uint64_t forest_size(const forest<A> &f) {
    if (std::holds_alternative<typename forest<A>::Empty>(f.v())) {
      return 0;
    }
    const auto &[t, rest] = std::get<typename forest<A>::Trees>(f.v());
    return tree_size<A>(*t) + forest_size<A>(*rest);
  }

  static uint64_t tree_sum(const tree<uint64_t> &t);
  static uint64_t forest_sum(const forest<uint64_t> &f);
  static inline const bool test_even_0 = is_even(0);
  static inline const bool test_even_4 = is_even(4);
  static inline const bool test_odd_3 = is_odd(3);
  static inline const bool test_odd_4 = is_odd(4);
  static inline const tree<uint64_t> simple_tree =
      tree<uint64_t>::node(forest<uint64_t>::trees(
          tree<uint64_t>::leaf(1),
          forest<uint64_t>::trees(tree<uint64_t>::leaf(2),
                                  forest<uint64_t>::empty())));
  static inline const tree<uint64_t> nested_tree =
      tree<uint64_t>::node(forest<uint64_t>::trees(
          tree<uint64_t>::node(forest<uint64_t>::trees(
              tree<uint64_t>::leaf(3), forest<uint64_t>::empty())),
          forest<uint64_t>::trees(tree<uint64_t>::leaf(4),
                                  forest<uint64_t>::empty())));
  static inline const uint64_t test_size_simple =
      tree_size<uint64_t>(simple_tree);
  static inline const uint64_t test_size_nested =
      tree_size<uint64_t>(nested_tree);
  static inline const uint64_t test_sum_simple = tree_sum(simple_tree);
  static inline const uint64_t test_sum_nested = tree_sum(nested_tree);
};
