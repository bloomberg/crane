#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct PatternImpossible {
  enum class Three { ONE, TWO, THREE };

  template <typename P> static P three_rect(P one, P two, P three0, Three t) {
    switch (t) {
    case Three::ONE: {
      return one;
    }
    case Three::TWO: {
      return two;
    }
    case Three::THREE: {
      return three0;
    }
    default:
      std::unreachable();
    }
  }

  template <typename P> static P three_rec(P one, P two, P three0, Three t) {
    return three_rect<P>(std::move(one), std::move(two), std::move(three0), t);
  }

  struct nested {
    // TYPES
    struct Leaf {
      uint64_t a0;
    };

    struct Node {
      std::shared_ptr<nested> a0;
      std::shared_ptr<nested> a1;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    nested() {}

    explicit nested(Leaf _v) : v_(std::move(_v)) {}

    explicit nested(Node _v) : v_(std::move(_v)) {}

    static nested leaf(uint64_t a0) { return nested(Leaf{a0}); }

    static nested node(crane::shared_child_slot<nested> a0,
                       crane::shared_child_slot<nested> a1) {
      return nested(Node{a0.take(), a1.take()});
    }

    // MANIPULATORS
    ~nested() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a1 && _alt->a1.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<nested>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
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

    nested(const nested &) = default;
    nested &operator=(const nested &) = default;
    nested(nested &&) = default;
    nested &operator=(nested &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F, typename G>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P nested_rect(F &&leaf, G &&node, const nested &n) {
    if (std::holds_alternative<nested::Leaf>(n.v())) {
      const auto &[n0] = std::get<nested::Leaf>(n.v());
      return leaf(n0);
    } else {
      const auto &[n0, n1] = std::get<nested::Node>(n.v());
      return node(*n0, nested_rect<P>(leaf, node, *n0), *n1,
                  nested_rect<P>(leaf, node, *n1));
    }
  }

  template <typename P, typename F, typename G>
  static P nested_rec(F &&leaf, G &&node, const nested &n) {
    return nested_rect<P>(leaf, node, n);
  }

  static uint64_t complex_match(Three x);
  static uint64_t nested_match(const nested &n);
  static uint64_t double_match(Three x, Three y);
  static uint64_t multi_arg_pattern(const nested &n);
  static inline const uint64_t test1 = complex_match(Three::ONE);
  static inline const uint64_t test2 =
      nested_match(nested::node(nested::leaf(5), nested::leaf(10)));
  static inline const uint64_t test3 = double_match(Three::ONE, Three::TWO);
};
