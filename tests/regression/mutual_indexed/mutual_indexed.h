#pragma once
/// @file

#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <utility>
#include <variant>

struct MutualIndexed {
  struct EvenTree;
  struct OddTree;

  struct EvenTree {
    // TYPES
    struct ELeaf {};

    struct ENode {
      uint64_t n;
      uint64_t a1;
      std::shared_ptr<OddTree> a2;
    };

    using variant_t = std::variant<ELeaf, ENode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    EvenTree() {}

    explicit EvenTree(ELeaf _v) : v_(_v) {}

    explicit EvenTree(ENode _v) : v_(std::move(_v)) {}

    static EvenTree eleaf() { return EvenTree(ELeaf{}); }

    static EvenTree enode(uint64_t n, uint64_t a1, OddTree a2) {
      return EvenTree(ENode{n, a1, std::make_shared<OddTree>(std::move(a2))});
    }

    // MANIPULATORS
    ~EvenTree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<ENode>(&_v)) {
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<EvenTree>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<OddTree>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<OddTree::ONode>(&_pv)) {
                if (_alt->a2 && _alt->a2.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a2));
                }
              }
            }
          }
        }
      }
    }

    EvenTree(const EvenTree &) = default;
    EvenTree &operator=(const EvenTree &) = default;
    EvenTree(EvenTree &&) = default;
    EvenTree &operator=(EvenTree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  struct OddTree {
    // TYPES
    struct ONode {
      uint64_t n;
      uint64_t a1;
      std::shared_ptr<EvenTree> a2;
    };

    using variant_t = std::variant<ONode>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    OddTree() {}

    explicit OddTree(ONode _v) : v_(std::move(_v)) {}

    static OddTree onode(uint64_t n, uint64_t a1, EvenTree a2) {
      return OddTree(ONode{n, a1, std::make_shared<EvenTree>(std::move(a2))});
    }

    // MANIPULATORS
    ~OddTree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      crane::small_vector<crane::obj> _stack = {};
      auto _drain_self = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<ONode>(&_v)) {
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            _stack.push_back(std::move(_alt->a2));
          }
        }
      };
      _drain_self(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (auto *_sp = crane::any_cast<std::shared_ptr<OddTree>>(&_cur)) {
          if (*_sp && _sp->use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            _drain_self((*_sp)->v_mut());
          }
        } else {
          if (auto *_sp = crane::any_cast<std::shared_ptr<EvenTree>>(&_cur)) {
            if (*_sp && _sp->use_count() == 1) {
              auto &_pv = (*_sp)->v_mut();
              if (auto *_alt = std::get_if<EvenTree::ENode>(&_pv)) {
                if (_alt->a2 && _alt->a2.use_count() == 1) {
                  _stack.push_back(std::move(_alt->a2));
                }
              }
            }
          }
        }
      }
    }

    OddTree(const OddTree &) = default;
    OddTree &operator=(const OddTree &) = default;
    OddTree(OddTree &&) = default;
    OddTree &operator=(OddTree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
  static P EvenTree_rect(P eLeaf, F &&eNode, uint64_t, const EvenTree &e) {
    if (std::holds_alternative<EvenTree::ELeaf>(e.v())) {
      return eLeaf;
    }
    const auto &[n0, n1, o] = std::get<EvenTree::ENode>(e.v());
    return eNode(n0, n1, *o);
  }

  template <typename P, typename F>
  static P EvenTree_rec(P eLeaf, F &&eNode, uint64_t _x, const EvenTree &e) {
    return EvenTree_rect<P>(std::move(eLeaf), eNode, _x, e);
  }

  template <typename P, typename F>
  static P OddTree_rect(F &&oNode, uint64_t, const OddTree &o) {
    const auto &[n0, n1, e] = std::get<OddTree::ONode>(o.v());
    return oNode(n0, n1, *e);
  }

  template <typename P, typename F>
  static P OddTree_rec(F &&oNode, uint64_t _x, const OddTree &o) {
    return OddTree_rect<P>(oNode, _x, o);
  }

  static uint64_t even_val(uint64_t _x, const EvenTree &t);
  static uint64_t odd_val(uint64_t _x, const OddTree &t);
  static inline const EvenTree leaf = EvenTree::eleaf();
  static inline const OddTree tree1 = OddTree::onode(0, 10, EvenTree::eleaf());
  static inline const EvenTree tree2 =
      EvenTree::enode(1, 20, OddTree::onode(0, 10, EvenTree::eleaf()));
  static inline const uint64_t test_leaf_val = even_val(0, leaf);
  static inline const uint64_t test_tree1_val = odd_val(1, tree1);
  static inline const uint64_t test_tree2_val = even_val(2, tree2);
};
