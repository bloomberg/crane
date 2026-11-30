#pragma once
/// @file
/// A local fixpoint polymorphic in a type of its own is lifted out of its
/// definition as a helper, and a helper whose recursion is not a tail loop
/// becomes a machine with a stack of frames.  Its frames may hold a
/// parameter by pointer wherever every value passed for it lies in what the
/// caller passed, as a function's do.
///
/// `zigzag`'s helper walks its first tree and passes its second either
/// itself or a subtree of the first: the second is not always passed a part
/// of what was passed for it, but always a part of what was passed for one
/// of them, so both can be held by pointer.

#include "crane_fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <stdexcept>
#include <utility>
#include <variant>

struct Nat {
  static bool even(uint64_t n);
};

struct LiftedHelperFramePointer {
  template <typename A> struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree<A>> a0;
      A a1;
      std::shared_ptr<tree<A>> a2;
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

    template <typename CraneU>
    tree(const tree<CraneU> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename tree<CraneU>::Leaf>(_other.v())) {
              return Leaf{};
            } else {
              const auto &[a0, a1, a2] =
                  std::get<typename tree<CraneU>::Node>(_other.v());
              return Node{
                  (a0 ? std::make_shared<tree<A>>(crane_convert<tree<A>>(*a0))
                      : nullptr),
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const CraneU &>) {
                      return crane_convert<A>(a1);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  (a2 ? std::make_shared<tree<A>>(crane_convert<tree<A>>(*a2))
                      : nullptr)};
            }
          }()) {}

    static tree<A> leaf() { return tree<A>(Leaf{}); }

    static tree<A> node(crane::shared_child_slot<tree<A>> a0, A a1,
                        crane::shared_child_slot<tree<A>> a2) {
      return tree<A>(Node{a0.take(), std::move(a1), a2.take()});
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
              (_alt->a2 && _alt->a2.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<tree<A>>> _stack = {};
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

    tree(const tree &) = default;
    tree &operator=(const tree &) = default;
    tree(tree &&) = default;
    tree &operator=(tree &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename T2, typename F1>
  static T2 tree_rect(T2 f, F1 &&f0, const tree<T1> &t) {
    // Explicit stack replaces the non-tail recursion of tree_rect: _call frames
    // are pending calls, _after frames resume a caller.
    struct _call {
      const tree<T1> *t;
    };

    struct _after_tree_rect_in_Node {
      std::shared_ptr<tree<T1>> a0;
      T1 a1;
      const tree<T1> *a2;
    };

    struct _after_tree_rect_in_Node_2 {
      std::shared_ptr<tree<T1>> a0;
      T1 a1;
      const tree<T1> *a2;
      T2 _tmp2;
    };

    using _frame = std::variant<_call, _after_tree_rect_in_Node,
                                _after_tree_rect_in_Node_2>;
    T2 _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &t = *_f.t;
        if (std::holds_alternative<typename tree<T1>::Leaf>(t.v())) {
          _result = f;
        } else {
          const auto &[a0, a1, a2] = std::get<typename tree<T1>::Node>(t.v());
          _stack.emplace_back(_after_tree_rect_in_Node{a0, a1, crane_raw(a2)});
          _stack.emplace_back(_call{crane_raw(a0)});
        }
      } else if (std::holds_alternative<_after_tree_rect_in_Node>(_popped)) {
        auto _f = std::move(std::get<_after_tree_rect_in_Node>(_popped));
        _stack.pop_back();
        std::shared_ptr<tree<T1>> a0 = std::move(_f.a0);
        auto a1 = std::move(_f.a1);
        const tree<T1> &a2 = *_f.a2;
        _stack.emplace_back(_after_tree_rect_in_Node_2{
            std::move(a0), std::move(a1), &a2, std::move(_result)});
        _stack.emplace_back(_call{&a2});
      } else {
        auto _f = std::move(std::get<_after_tree_rect_in_Node_2>(_popped));
        _stack.pop_back();
        std::shared_ptr<tree<T1>> a0 = std::move(_f.a0);
        auto a1 = std::move(_f.a1);
        const tree<T1> &a2 = *_f.a2;
        _result = f0(*a0, std::move(_f._tmp2), a1, a2, std::move(_result));
      }
    }
    return _result;
  }

  template <typename T1, typename T2, typename F1>
  static T2 tree_rec(T2 f, F1 &&f0, const tree<T1> &t) {
    return tree_rect<T1, T2>(std::move(f), f0, t);
  }

  template <typename T1> static uint64_t depth_at(const tree<T1> &b) {
    if (std::holds_alternative<typename tree<T1>::Leaf>(b.v())) {
      return 0;
    } else {
      return 1;
    }
  }

  template <typename T1>
  static uint64_t zigzag_crane_go(const tree<T1> a, const tree<T1> b) {
    // Explicit stack replaces the non-tail recursion of zigzag_crane_go: _call
    // frames are pending calls, _after frames resume a caller.
    struct _call {
      const tree<T1> *b;
      const tree<T1> *a;
    };

    struct _after_zigzag_crane_go_in_Node {
      const tree<T1> *a0;
      const tree<T1> *a2;
    };

    struct _after_zigzag_crane_go_in_Node_2 {
      uint64_t _tmp2;
    };

    using _frame = std::variant<_call, _after_zigzag_crane_go_in_Node,
                                _after_zigzag_crane_go_in_Node_2>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&b, &a});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &b = *_f.b;
        const tree<T1> &a = *_f.a;
        if (std::holds_alternative<typename tree<T1>::Leaf>(a.v())) {
          _result = depth_at<T1>(b);
        } else {
          const auto &[a0, _, a2] = std::get<typename tree<T1>::Node>(a.v());
          _stack.emplace_back(
              _after_zigzag_crane_go_in_Node{crane_raw(a0), crane_raw(a2)});
          _stack.emplace_back(_call{&b, crane_raw(a0)});
        }
      } else if (
              std::holds_alternative<_after_zigzag_crane_go_in_Node>(_popped)) {
        auto _f = std::move(std::get<_after_zigzag_crane_go_in_Node>(_popped));
        _stack.pop_back();
        const tree<T1> &a0 = *_f.a0;
        const tree<T1> &a2 = *_f.a2;
        _stack.emplace_back(_after_zigzag_crane_go_in_Node_2{_result});
        _stack.emplace_back(_call{&a0, &a2});
      } else {
        auto _f =
            std::move(std::get<_after_zigzag_crane_go_in_Node_2>(_popped));
        _stack.pop_back();
        _result = _f._tmp2 + _result;
      }
    }
    return _result;
  }

  /// Each leaf of `a` counts 1 where the tree passed beside it is a node.
  /// Used at two types, the fixpoint stays polymorphic, and is lifted.
  static uint64_t zigzag(const tree<uint64_t> &t, const tree<uint64_t> &u,
                         const tree<bool> &s, const tree<bool> &w);

  /// The same recursion at the top level, not lifted: the driver's
  /// reference.
  template <typename T1>
  static uint64_t go_ref(const tree<T1> &a, const tree<T1> &b) {
    // Explicit stack replaces the non-tail recursion of go_ref: _call frames
    // are pending calls, _after frames resume a caller.
    struct _call {
      const tree<T1> *b;
      const tree<T1> *a;
    };

    struct _after_go_ref_in_Node {
      const tree<T1> *a0;
      const tree<T1> *a2;
    };

    struct _after_go_ref_in_Node_2 {
      uint64_t _tmp2;
    };

    using _frame =
        std::variant<_call, _after_go_ref_in_Node, _after_go_ref_in_Node_2>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&b, &a});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto _f = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &b = *_f.b;
        const tree<T1> &a = *_f.a;
        if (std::holds_alternative<typename tree<T1>::Leaf>(a.v())) {
          _result = depth_at<T1>(b);
        } else {
          const auto &[a0, _, a2] = std::get<typename tree<T1>::Node>(a.v());
          _stack.emplace_back(
              _after_go_ref_in_Node{crane_raw(a0), crane_raw(a2)});
          _stack.emplace_back(_call{&b, crane_raw(a0)});
        }
      } else if (std::holds_alternative<_after_go_ref_in_Node>(_popped)) {
        auto _f = std::move(std::get<_after_go_ref_in_Node>(_popped));
        _stack.pop_back();
        const tree<T1> &a0 = *_f.a0;
        const tree<T1> &a2 = *_f.a2;
        _stack.emplace_back(_after_go_ref_in_Node_2{_result});
        _stack.emplace_back(_call{&a0, &a2});
      } else {
        auto _f = std::move(std::get<_after_go_ref_in_Node_2>(_popped));
        _stack.pop_back();
        _result = _f._tmp2 + _result;
      }
    }
    return _result;
  }

  static tree<bool> full_bool(uint64_t n);
  static tree<uint64_t> spine(uint64_t n);
  static tree<uint64_t> full(uint64_t n);
};
