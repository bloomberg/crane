#pragma once
/// @file
/// Perceus reuse for a node with two children, as a map's is: updating the
/// value at a key rebuilds the node it is at, and the rebuild recycles the
/// node's first child's cell. Under `BoxedFields`, so that the other child is
/// behind a pointer and the value in a `crane::field`, and both are read out of
/// the recycled node the way they are stored.

#include <cstdint>
#include <memory>
#include <optional>
#include <utility>
#include <variant>
#define CRANE_NON_ATOMIC_RC 1
#include "field.h"
#include "rc.h"
#include "small_vector.h"

struct ReuseTwoChildren {
  template <typename A> struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      crane::rc<tree<A>> a0;
      uint64_t a1;
      crane::field<A> a2;
      crane::rc<tree<A>> a3;
    };

    using variant_t = std::variant<Leaf, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    tree() {}

    explicit tree(Leaf _v) : v_(_v) {}

    explicit tree(Node _v) : v_(std::move(_v)) {}

    static tree<A> leaf() { return tree<A>(Leaf{}); }

    static tree<A> node(crane::child_slot<tree<A>> a0, uint64_t a1, A a2,
                        crane::child_slot<tree<A>> a3) {
      return tree<A>(
          Node{a0.take(), a1, crane::field<A>(std::move(a2)), a3.take()});
    }

    static tree<A> node_crane_reuse(crane::rc<tree<A>> _tok, tree<A> a0,
                                    uint64_t a1, A a2, tree<A> a3) {
      return tree<A>(
          Node{crane::make_rc_reusing<tree<A>>(std::move(_tok), std::move(a0)),
               a1, crane::field<A>(std::move(a2)),
               crane::make_rc<tree<A>>(std::move(a3))});
    }

    // MANIPULATORS
    ~tree() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Leaf>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->a0 && _alt->a0.use_count() == 1) ||
              (_alt->a3 && _alt->a3.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<crane::rc<tree<A>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a0 && _alt->a0.use_count() == 1) {
            _stack.push_back(std::move(_alt->a0));
          }
          if (_alt->a3 && _alt->a3.use_count() == 1) {
            _stack.push_back(std::move(_alt->a3));
          }
        }
      };
      _drain(v_mut());
      while (!_stack.empty()) {
        auto _cur = std::move(_stack.back());
        _stack.pop_back();
        if (_cur.use_count() == 1) {
          _drain(_cur->v_mut());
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

  template <typename A, typename P, typename F1>
  static P tree_rect(P f, F1 &&f0, const tree<A> &t) {
    if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
      return f;
    } else {
      const auto &[t2, n, y, t3] = std::get<typename tree<A>::Node>(t.v());
      return f0(*t2, tree_rect<A, P>(f, f0, *t2), n, crane::unbox(y), *t3,
                tree_rect<A, P>(f, f0, *t3));
    }
  }

  template <typename A, typename P, typename F1>
  static P tree_rec(P f, F1 &&f0, const tree<A> &t) {
    return tree_rect<A, P>(std::move(f), f0, t);
  }

  template <typename A>
  static tree<A> insert(uint64_t k, const A &v, tree<A> t) {
    // Reuse the matched cell in place when this is its only owner; otherwise
    // rebuild.
    if (t.v().index() == 1) {
      if (std::get<typename tree<A>::Node>(t.v_mut()).a0.use_count() == 1) {
        tree<A> l = std::move(*std::get<typename tree<A>::Node>(t.v_mut()).a0);
        uint64_t k_ = std::move(std::get<typename tree<A>::Node>(t.v_mut()).a1);
        A v_ = crane::unbox(std::get<typename tree<A>::Node>(t.v_mut()).a2);
        tree<A> r = *std::get<typename tree<A>::Node>(t.v_mut()).a3;
        if (k < k_) {
          return tree<A>::node_crane_reuse(
              std::move(std::get<typename tree<A>::Node>(t.v_mut()).a0),
              insert<A>(k, v, std::move(l)), k_, std::move(v_), std::move(r));
        }
        if (k_ < k) {
          return tree<A>::node_crane_reuse(
              std::move(std::get<typename tree<A>::Node>(t.v_mut()).a0),
              std::move(l), k_, std::move(v_), insert<A>(k, v, std::move(r)));
        }
        return tree<A>::node_crane_reuse(
            std::move(std::get<typename tree<A>::Node>(t.v_mut()).a0),
            std::move(l), k, v, std::move(r));
      }
      if (std::holds_alternative<typename tree<A>::Leaf>(t.v_mut())) {
        return tree<A>::node(tree<A>::leaf(), k, v, tree<A>::leaf());
      } else {
        auto &[l, k_, v_, r] = std::get<typename tree<A>::Node>(t.v_mut());
        if (k < k_) {
          return tree<A>::node(insert<A>(k, v, *l), std::move(k_),
                               crane::unbox(v_), crane::child(r));
        }
        if (k_ < k) {
          return tree<A>::node(crane::child(l), std::move(k_), crane::unbox(v_),
                               insert<A>(k, v, *r));
        }
        return tree<A>::node(crane::child(l), k, v, crane::child(r));
      }
    } else {
      if (std::holds_alternative<typename tree<A>::Leaf>(t.v_mut())) {
        return tree<A>::node(tree<A>::leaf(), k, v, tree<A>::leaf());
      } else {
        auto &[l, k_, v_, r] = std::get<typename tree<A>::Node>(t.v_mut());
        if (k < k_) {
          return tree<A>::node(insert<A>(k, v, *l), std::move(k_),
                               crane::unbox(v_), crane::child(r));
        }
        if (k_ < k) {
          return tree<A>::node(crane::child(l), std::move(k_), crane::unbox(v_),
                               insert<A>(k, v, *r));
        }
        return tree<A>::node(crane::child(l), k, v, crane::child(r));
      }
    }
  }

  template <typename A>
  static std::optional<A> find(uint64_t k, const tree<A> &t) {
    if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
      return std::optional<A>();
    } else {
      const auto &[l, k_, v, r] = std::get<typename tree<A>::Node>(t.v());
      if (k < k_) {
        return find<A>(k, *l);
      }
      return k_ < k ? find<A>(k, *r) : std::make_optional<A>(crane::unbox(v));
    }
  }

  template <typename A> static uint64_t size(const tree<A> &t) {
    if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
      return 0;
    } else {
      const auto &[l, _, _, r] = std::get<typename tree<A>::Node>(t.v());
      return 1 + size<A>(*l) + size<A>(*r);
    }
  }

  static inline const tree<uint64_t> t0 =
      insert<uint64_t>(
          5, UINT64_C(50),
          insert<uint64_t>(
              3, UINT64_C(30),
              insert<uint64_t>(8, UINT64_C(80),
                               insert<uint64_t>(
                                   1, UINT64_C(10),
                                   insert<uint64_t>(4, UINT64_C(40),
                                                    tree<uint64_t>::leaf())))));
  static inline const tree<uint64_t> t1 =
      insert<uint64_t>(3, UINT64_C(33), insert<uint64_t>(8, UINT64_C(88), t0));
  static inline const uint64_t result = []() -> uint64_t {
    auto _cs = find<uint64_t>(3, t1);
    if (_cs.has_value()) {
      const uint64_t &a = *_cs;
      auto _cs1 = find<uint64_t>(8, t1);
      if (_cs1.has_value()) {
        const uint64_t &b = *_cs1;
        auto _cs2 = find<uint64_t>(5, t1);
        if (_cs2.has_value()) {
          const uint64_t &c = *_cs2;
          return a + b + c + size<uint64_t>(t1);
        } else {
          return 0;
        }
      } else {
        return 0;
      }
    } else {
      return 0;
    }
  }();
};
