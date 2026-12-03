#pragma once
/// @file

#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <type_traits>
#include <utility>
#include <variant>

struct WrapperNestedRecursionNoDrain {
  /// A user-defined wrapper. Nothing special about it: one type parameter, one
  /// constructor, one field.
  template <typename A> struct box {
    // DATA
    A a0;

    // ACCESSORS
    box<A> clone() const { return {a0}; }

    // CREATORS
    static box<A> box0(A a0) { return {std::move(a0)}; }

    template <typename T1, typename F> T1 box_rec(F &&box0) const {
      return this->template box_rect<T1>(box0);
    }

    template <typename T1, typename F>
      requires std::is_invocable_r_v<T1, F &, const A &>
    T1 box_rect(F &&box0) const {
      const auto &[a] = *this;
      return box0(a);
    }
  };

  /// `WrapperNestedRecursionNoDrain::rose`'s recursive occurrence sits inside
  /// `WrapperNestedRecursionNoDrain::box`, so it is neither a direct
  /// self-reference nor a self-reference through a list. The drain classifier
  /// (`"classify_ml_self_ref"` in "src/gen_decls.ml") used to recognise only
  /// those two shapes, reported no self-recursion here, and emitted no
  /// iterative destructor for `WrapperNestedRecursionNoDrain::rose` at all.
  /// Destruction then fell back to the default member-wise `~shared_ptr` chain,
  /// recursing once per level and overflowing the C++ call stack on a deep
  /// value (CWE-674).
  ///
  /// It now classifies recursion through a flat single-constructor wrapper too,
  /// and the generated `~rose` reaches through a uniquely-owned
  /// `WrapperNestedRecursionNoDrain::box` cell to move the nested
  /// `WrapperNestedRecursionNoDrain::rose` onto its worklist.
  struct rose {
    // TYPES
    struct RLeaf {
      uint64_t a0;
    };

    struct RNode {
      std::shared_ptr<box<rose>> a0;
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

    static rose rnode(box<rose> a0) {
      return rose(RNode{std::make_shared<box<rose>>(std::move(a0))});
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
            _stack.push_back(std::make_shared<rose>(std::move(_alt->a0->a0)));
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

    template <typename P, typename F, typename G>
    P rose_rec(F &&rLeaf, G &&rNode) const {
      return this->template rose_rect<P>(rLeaf, rNode);
    }

    template <typename P, typename F, typename G>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    P rose_rect(F &&rLeaf, G &&rNode) const {
      if (std::holds_alternative<RLeaf>(this->v())) {
        const auto &[n] = std::get<RLeaf>(this->v());
        return rLeaf(n);
      } else {
        const auto &[b] = std::get<RNode>(this->v());
        return rNode(*b);
      }
    }
  };

  static rose deep(uint64_t n);
  static uint64_t test_deep(uint64_t n);
};
