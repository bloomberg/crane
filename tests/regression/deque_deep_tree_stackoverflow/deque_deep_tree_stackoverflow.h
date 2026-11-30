#pragma once
/// @file
/// WIP test: demonstrate stack overflow in destructor for rose trees
/// when list is mapped to std::deque via DequeList.
///
/// The issue: with DequeList, the iterative destructor does NOT drain
/// the deque field (since it's an inline-custom list type). When a rose
/// tree is deeply nested (each node has exactly one child in its deque),
/// destruction follows:
/// ~RoseTree() -\> member destruction -\> ~shared_ptr\<deque\<RoseTree\>\>()
/// -\> ~deque\<RoseTree\>() -\> ~RoseTree() for each element -\> ...
///
/// The recursion depth equals the tree depth. For a tree of depth 100K+,
/// this overflows the C++ call stack.

#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <deque>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct DequeDeepTreeStackoverflow {
  struct rose {
    // TYPES
    struct RLeaf {
      uint64_t a0;
    };

    struct RNode {
      std::shared_ptr<std::deque<rose>> a0;
    };

    using variant_t = std::variant<RLeaf, RNode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    rose() {}

    explicit rose(RLeaf _v) : v_(std::move(_v)) {}

    explicit rose(RNode _v) : v_(std::move(_v)) {}

    static rose rleaf(uint64_t a0) { return rose(RLeaf{a0}); }

    static rose rnode(std::deque<rose> a0) {
      return rose(RNode{std::make_shared<std::deque<rose>>(std::move(a0))});
    }

    // MANIPULATORS
    ~rose() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<RLeaf>(v_mut())) {
        return;
      }
      crane::small_vector<std::shared_ptr<rose>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<RNode>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            for (auto &_elem : *_alt->a0) {
              _stack.push_back(std::make_shared<rose>(std::move(_elem)));
            }
            _alt->a0.reset();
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

    rose(const rose &) = default;
    rose &operator=(const rose &) = default;
    rose(rose &&) = default;
    rose &operator=(rose &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename F0, typename F1>
    requires std::is_invocable_r_v<T1, F0 &, const uint64_t &>
  static T1 rose_rect(F0 &&f, F1 &&f0, const rose &r) {
    if (std::holds_alternative<typename rose::RLeaf>(r.v())) {
      const auto &[a0] = std::get<typename rose::RLeaf>(r.v());
      return f(a0);
    } else {
      const auto &[a0] = std::get<typename rose::RNode>(r.v());
      return f0(*a0);
    }
  }

  template <typename T1, typename F0, typename F1>
  static T1 rose_rec(F0 &&f, F1 &&f0, const rose &r) {
    return rose_rect<T1>(f, f0, r);
  }

  static rose deep_tree(uint64_t depth);
  static uint64_t test_deep(uint64_t n);
};
