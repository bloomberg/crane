#pragma once
/// @file
/// A local fixpoint polymorphic in a type of its own is lifted out of its
/// definition as a helper, and a helper whose recursion is not a tail loop
/// becomes a machine with a stack of frames. Its frames may hold a parameter by
/// pointer wherever every value passed for it lies in what the caller passed,
/// as a function's do.
///
/// `zigzag`'s helper walks its first tree and passes its second either itself
/// or a subtree of the first: the second is not always passed a part of what
/// was passed for it, but always a part of what was passed for one of them, so
/// both can be held by pointer.

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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

  template <typename A, typename P, typename F1>
  static P tree_rect(P f, F1 &&f0, const tree<A> &t) {
    // Explicit stack for the non-tail recursion of tree_rect.
    struct _call {
      const tree<A> *t;
    };

    struct _after_first_tree_rect {
      std::shared_ptr<tree<A>> t0;
      A y;
      const tree<A> *t1;
    };

    struct _after_second_tree_rect {
      std::shared_ptr<tree<A>> t0;
      A y;
      const tree<A> *t1;
      P tree_rect_result;
    };

    using _frame =
        std::variant<_call, _after_first_tree_rect, _after_second_tree_rect>;
    P _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&t});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [t_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<A> &t = *t_ptr;
        if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
          _result = f;
        } else {
          const auto &[t0, y, t1] = std::get<typename tree<A>::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{t0, y, t1.get()});
          _stack.emplace_back(_call{t0.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
        auto [t0, y, t1_ptr] =
            std::move(std::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        const tree<A> &t1 = *t1_ptr;
        _stack.emplace_back(_after_second_tree_rect{std::move(t0), std::move(y),
                                                    &t1, std::move(_result)});
        _stack.emplace_back(_call{&t1});
      } else {
        auto [t0, y, t1_ptr, tree_rect_result] =
            std::move(std::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        const tree<A> &t1 = *t1_ptr;
        _result =
            f0(*t0, std::move(tree_rect_result), y, t1, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F1>
  static P tree_rec(P f, F1 &&f0, const tree<A> &t) {
    return tree_rect<A, P>(std::move(f), f0, t);
  }

  template <typename B> static uint64_t depth_at(const tree<B> &b) {
    if (std::holds_alternative<typename tree<B>::Leaf>(b.v())) {
      return 0;
    } else {
      return 1;
    }
  }

  template <typename T1>
  static uint64_t zigzag_crane_go(const tree<T1> a, const tree<T1> b) {
    // Explicit stack for the non-tail recursion of zigzag_crane_go.
    struct _call {
      const tree<T1> *b;
      const tree<T1> *a;
    };

    struct _after_first_zigzag_crane_go {
      const tree<T1> *l;
      const tree<T1> *r;
    };

    struct _after_second_zigzag_crane_go {
      uint64_t zigzag_crane_go_result;
    };

    using _frame = std::variant<_call, _after_first_zigzag_crane_go,
                                _after_second_zigzag_crane_go>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&b, &a});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [b_ptr, a_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<T1> &b = *b_ptr;
        const tree<T1> &a = *a_ptr;
        if (std::holds_alternative<typename tree<T1>::Leaf>(a.v())) {
          _result = depth_at<T1>(b);
        } else {
          const auto &[l, _, r] = std::get<typename tree<T1>::Node>(a.v());
          _stack.emplace_back(_after_first_zigzag_crane_go{l.get(), r.get()});
          _stack.emplace_back(_call{&b, l.get()});
        }
      } else if (std::holds_alternative<_after_first_zigzag_crane_go>(_popped)) {
        auto [l_ptr, r_ptr] =
            std::move(std::get<_after_first_zigzag_crane_go>(_popped));
        _stack.pop_back();
        const tree<T1> &l = *l_ptr;
        const tree<T1> &r = *r_ptr;
        _stack.emplace_back(_after_second_zigzag_crane_go{_result});
        _stack.emplace_back(_call{&l, &r});
      } else {
        auto [zigzag_crane_go_result] =
            std::move(std::get<_after_second_zigzag_crane_go>(_popped));
        _stack.pop_back();
        _result = zigzag_crane_go_result + _result;
      }
    }
    return _result;
  }

  /// Each leaf of `a` counts 1 where the tree passed beside it is a node. Used
  /// at two types, the fixpoint stays polymorphic, and is lifted.
  static uint64_t zigzag(const tree<uint64_t> &t, const tree<uint64_t> &u,
                         const tree<bool> &s, const tree<bool> &w);

  /// The same recursion at the top level, not lifted: the driver's reference.
  template <typename B>
  static uint64_t go_ref(const tree<B> &a, const tree<B> &b) {
    // Explicit stack for the non-tail recursion of go_ref.
    struct _call {
      const tree<B> *b;
      const tree<B> *a;
    };

    struct _after_first_go_ref {
      const tree<B> *l;
      const tree<B> *r;
    };

    struct _after_second_go_ref {
      uint64_t go_ref_result;
    };

    using _frame =
        std::variant<_call, _after_first_go_ref, _after_second_go_ref>;
    uint64_t _result{};
    crane::small_vector<_frame> _stack;
    _stack.emplace_back(_call{&b, &a});
    while (!_stack.empty()) {
      _frame &_popped = _stack.back();
      if (std::holds_alternative<_call>(_popped)) {
        auto [b_ptr, a_ptr] = std::move(std::get<_call>(_popped));
        _stack.pop_back();
        const tree<B> &b = *b_ptr;
        const tree<B> &a = *a_ptr;
        if (std::holds_alternative<typename tree<B>::Leaf>(a.v())) {
          _result = depth_at<B>(b);
        } else {
          const auto &[l, _, r] = std::get<typename tree<B>::Node>(a.v());
          _stack.emplace_back(_after_first_go_ref{l.get(), r.get()});
          _stack.emplace_back(_call{&b, l.get()});
        }
      } else if (std::holds_alternative<_after_first_go_ref>(_popped)) {
        auto [l_ptr, r_ptr] = std::move(std::get<_after_first_go_ref>(_popped));
        _stack.pop_back();
        const tree<B> &l = *l_ptr;
        const tree<B> &r = *r_ptr;
        _stack.emplace_back(_after_second_go_ref{_result});
        _stack.emplace_back(_call{&l, &r});
      } else {
        auto [go_ref_result] =
            std::move(std::get<_after_second_go_ref>(_popped));
        _stack.pop_back();
        _result = go_ref_result + _result;
      }
    }
    return _result;
  }

  static tree<bool> full_bool(uint64_t n);
  static tree<uint64_t> spine(uint64_t n);
  static tree<uint64_t> full(uint64_t n);
};
