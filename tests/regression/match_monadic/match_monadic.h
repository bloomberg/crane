#pragma once
/// @file
/// Tests for pattern matching in monadic context.
/// Targets match on custom inductives, nested matches, and
/// match arms with effects.

#include "crane_fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <iostream>
#include <memory>
#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <variant>

enum class Color;
template <typename A> struct Tree;
/// A simple custom inductive for testing
enum class Color { RED, GREEN, BLUE };

/// A parameterized inductive
template <typename A> struct Tree {
  // TYPES
  struct Leaf {};

  struct Node {
    std::shared_ptr<Tree<A>> a0;
    A a1;
    std::shared_ptr<Tree<A>> a2;
  };

  using variant_t = std::variant<Leaf, Node>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Tree() {}

  explicit Tree(Leaf _v) : v_(_v) {}

  explicit Tree(Node _v) : v_(std::move(_v)) {}

  template <typename CraneU>
  Tree(const Tree<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename Tree<CraneU>::Leaf>(_other.v())) {
            return Leaf{};
          } else {
            const auto &[a0, a1, a2] =
                std::get<typename Tree<CraneU>::Node>(_other.v());
            return Node{
                (a0 ? std::make_shared<Tree<A>>(crane_convert<Tree<A>>(*a0))
                    : nullptr),
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a1);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (a2 ? std::make_shared<Tree<A>>(crane_convert<Tree<A>>(*a2))
                    : nullptr)};
          }
        }()) {}

  static Tree<A> leaf() { return Tree<A>(Leaf{}); }

  static Tree<A> node(crane::shared_child_slot<Tree<A>> a0, A a1,
                      crane::shared_child_slot<Tree<A>> a2) {
    return Tree<A>(Node{a0.take(), std::move(a1), a2.take()});
  }

  // MANIPULATORS
  ~Tree() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    if (std::holds_alternative<Leaf>(v_mut())) {
      return;
    }
    if (auto *_alt = std::get_if<Node>(&v_mut())) {
      if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
            (_alt->a2 && _alt->a2.use_count() == 1))) {
        return;
      }
    }
    crane::small_vector<std::shared_ptr<Tree<A>>> _stack = {};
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

  Tree(const Tree &) = default;
  Tree &operator=(const Tree &) = default;
  Tree(Tree &&) = default;
  Tree &operator=(Tree &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

struct MatchMonadic {
  /// 1. Match on custom inductive with effects in each arm
  static std::string color_name(Color c);
  /// 2. Match on bool inside a bind chain
  static std::string conditional_read(bool b);
  /// 3. Nested match: match on result of another match
  static std::string nested_match(uint64_t n, bool b);
  /// 4. Match on option in monadic context
  static uint64_t handle_option(std::optional<uint64_t> o);
  /// 5. Recursive function matching on tree
  static uint64_t tree_sum(const Tree<uint64_t> &t);
  /// 6. Match result used in bind
  static std::string match_then_bind(uint64_t n);
  /// 7. Match inside a bind continuation
  static int64_t bind_then_match();
  /// 8. Multiple matches in sequence
  static std::string multi_match(bool a, bool b);
};
