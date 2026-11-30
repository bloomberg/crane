#pragma once
/// @file
/// A function of a nested module whose type names one of the module's type
/// aliases stays a function: the eponymous type's struct, where a method is
/// written, is ahead of the alias.  The module's frame kept it one, but the
/// registry's scan still made it a method.  For the eponymous record that
/// meant calls written as calls of a method the record never got, and the
/// function written nowhere (<tt>Bag{\.\.\.}\.get()</tt>); for the eponymous
/// inductive,
/// a method naming the alias inside the struct declared ahead of it
/// (`size count() const` before `using size = Nat`).

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

struct Nat;

/// nat is the datatype of natural numbers built from `O` and successor `S`;
/// note that the constructor name is the letter O.
/// Numbers in nat can be denoted using a decimal notation;
/// e.g. `3%nat` abbreviates `S (S (S O))`
struct Nat {
  // TYPES
  struct O {};

  struct S {
    std::shared_ptr<Nat> a0;
  };

  using variant_t = std::variant<O, S>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Nat() {}

  explicit Nat(O _v) : v_(_v) {}

  explicit Nat(S _v) : v_(std::move(_v)) {}

  static Nat o() { return Nat(O{}); }

  static Nat s(crane::shared_child_slot<Nat> a0) { return Nat(S{a0.take()}); }

  // MANIPULATORS
  ~Nat() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<Nat> {
      if (auto *_alt = std::get_if<S>(&_v)) {
        if (_alt->a0 && _alt->a0.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a0);
        }
      }
      return nullptr;
    };
    std::shared_ptr<Nat> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  Nat(const Nat &) = default;
  Nat &operator=(const Nat &) = default;
  Nat(Nat &&) = default;
  Nat &operator=(Nat &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  bool eqb(const Nat &m) const {
    // Loop replaces the tail recursion: each recursive call updates the loop
    // variables.
    const Nat *_loop_self = this;
    const Nat *_loop_m = &m;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return true;
        } else {
          return false;
        }
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        if (std::holds_alternative<typename Nat::O>(_loop_m->v())) {
          return false;
        } else {
          const auto &[a00] = std::get<typename Nat::S>(_loop_m->v());
          _loop_self = crane_raw(a0);
          _loop_m = crane_raw(a00);
        }
      }
    }
  }

  Nat add(Nat m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<Nat> _root{};
    std::shared_ptr<Nat> *_write = nullptr;
    const Nat *_loop_self = this;
    while (true) {
      auto &&_sv = *_loop_self;
      if (std::holds_alternative<typename Nat::O>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<Nat>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a0] = std::get<typename Nat::S>(_sv.v());
        auto _cell = typename Nat::S(nullptr);
        Nat &_node =
            (_write ? *(*_write = std::make_shared<Nat>(std::move(_cell)))
                    : _root.emplace(std::move(_cell)));
        _write = &std::get<typename Nat::S>(_node.v_mut()).a0;
        _loop_self = crane_raw(a0);
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct MethodTypeNamesModuleAlias {
  struct Bag {
    Nat a;
    Nat n;
    using flag = bool;
    static flag get(const Bag &b);
  };

  struct Tree {
    struct tree {
      // TYPES
      struct Leaf {};

      struct Node {
        std::shared_ptr<tree> l;
        std::shared_ptr<tree> r;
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

      static tree leaf() { return tree(Leaf{}); }

      static tree node(crane::shared_child_slot<tree> l,
                       crane::shared_child_slot<tree> r) {
        return tree(Node{l.take(), r.take()});
      }

      // MANIPULATORS
      ~tree() {
        // Release the children this node alone owns in a loop, not recursively,
        // so a deep value cannot overflow the stack.
        if (std::holds_alternative<Leaf>(v_mut())) {
          return;
        }
        if (auto *_alt = std::get_if<Node>(&v_mut())) {
          if (!((_alt->l && _alt->l.use_count() == 1) ||
                (_alt->r && _alt->r.use_count() == 1))) {
            return;
          }
        }
        crane::small_vector<std::shared_ptr<tree>> _stack = {};
        auto _drain = [&](variant_t &_v) {
          if (auto *_alt = std::get_if<Node>(&_v)) {
            if (_alt->l && _alt->l.use_count() == 1) {
              _stack.push_back(std::move(_alt->l));
            }
            if (_alt->r && _alt->r.use_count() == 1) {
              _stack.push_back(std::move(_alt->r));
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

      template <typename T1, typename F1> T1 tree_rect(T1 f, F1 &&f0) const {
        const tree *_self = this;

        // Explicit stack replaces the non-tail recursion of tree_rect: _call
        // frames are pending calls, _after frames resume a caller.
        struct _call {
          const tree *_self;
        };

        struct _after_tree_rect_in_Node {
          std::shared_ptr<tree> l0;
          const tree *r0;
        };

        struct _after_tree_rect_in_Node_2 {
          std::shared_ptr<tree> l0;
          const tree *r0;
          T1 _tmp2;
        };

        using _frame = std::variant<_call, _after_tree_rect_in_Node,
                                    _after_tree_rect_in_Node_2>;
        T1 _result{};
        crane::small_vector<_frame> _stack;
        _stack.emplace_back(_call{_self});
        while (!_stack.empty()) {
          _frame &_popped = _stack.back();
          if (std::holds_alternative<_call>(_popped)) {
            auto _f = std::move(std::get<_call>(_popped));
            _stack.pop_back();
            const tree *_self = _f._self;
            auto &&_sv = *_self;
            if (std::holds_alternative<typename tree::Leaf>(_sv.v())) {
              _result = f;
            } else {
              const auto &[l0, r0] = std::get<typename tree::Node>(_sv.v());
              _stack.emplace_back(_after_tree_rect_in_Node{l0, crane_raw(r0)});
              _stack.emplace_back(_call{crane_raw(l0)});
            }
          } else if (std::holds_alternative<_after_tree_rect_in_Node>(_popped)) {
            auto _f = std::move(std::get<_after_tree_rect_in_Node>(_popped));
            _stack.pop_back();
            std::shared_ptr<tree> l0 = std::move(_f.l0);
            const tree &r0 = *_f.r0;
            _stack.emplace_back(_after_tree_rect_in_Node_2{std::move(l0), &r0,
                                                           std::move(_result)});
            _stack.emplace_back(_call{_f.r0});
          } else {
            auto _f = std::move(std::get<_after_tree_rect_in_Node_2>(_popped));
            _stack.pop_back();
            std::shared_ptr<tree> l0 = std::move(_f.l0);
            const tree &r0 = *_f.r0;
            _result = f0(*l0, std::move(_f._tmp2), r0, std::move(_result));
          }
        }
        return _result;
      }

      template <typename T1, typename F1> T1 tree_rec(T1 f, F1 &&f0) const {
        return this->template tree_rect<T1>(std::move(f), f0);
      }
    };

    using size = Nat;
    static size count(const tree &t);
  };

  static inline const bool use =
      Bag::get(Bag{Nat::o(), Nat::s(Nat::s(Nat::s(Nat::o())))});
  static inline const Nat leaves =
      Tree::count(Tree::tree::node(Tree::tree::leaf(), Tree::tree::leaf()));
};
