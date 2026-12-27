#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations.
template <typename A> struct List {
  // TYPES
  struct Nil {};

  struct Cons {
    A a;
    std::shared_ptr<List<A>> l;
  };

  using variant_t = std::variant<Nil, Cons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  List() {}

  explicit List(Nil _v) : v_(_v) {}

  explicit List(Cons _v) : v_(std::move(_v)) {}

  template <typename U>
  explicit List(crane::source_node<List<U>> _node)
      : v_([&](const List<U> &_other) -> variant_t {
          if (std::holds_alternative<typename List<U>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] = std::get<typename List<U>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  List(const List<U> &_other) : List(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](List<A> &_to, const List<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename List<U>::Cons>(&_from.v())) {
            if (_src->l) {
              std::get<Cons>(_to.v_mut())
                  .l = std::make_shared<List<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Cons>(_to.v_mut()).l, _src->l);
            }
          }
        });
  }

  static List<A> nil() { return List<A>(Nil{}); }

  static List<A> cons(A a, crane::shared_child_slot<List<A>> l) {
    return List<A>(Cons{std::move(a), l.take()});
  }

  // MANIPULATORS
  ~List() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<List<A>> {
      if (auto *_alt = std::get_if<Cons>(&_v)) {
        if (_alt->l && _alt->l.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->l);
        }
      }
      return nullptr;
    };
    std::shared_ptr<List<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  List(const List &) = default;
  List &operator=(const List &) = default;
  List(List &&) = default;
  List &operator=(List &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t length() const {
    std::size_t _pending = 0;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[_, l_] = *c;
      ++_pending;
      cur = l_.get();
    }
    return _pending;
  }
};

/// `(sigT A P)`, or more suggestively `{x:A & (P x)}` is a Sigma-type.
/// Similarly for `(sigT2 A P Q)`, also written `{x:A & (P x) & (Q x)}`.
template <typename A, typename P> struct SigT {
  // DATA
  A x;
  P a1;

  // ACCESSORS
  SigT<A, P> clone() const { return {x, a1}; }

  template <typename U0, typename U1> operator SigT<U0, U1>() const {
    return {[&]() -> U0 {
              if constexpr (crane_convertible<U0, const A &>) {
                return crane_convert<U0>(x);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }(),
            [&]() -> U1 {
              if constexpr (crane_convertible<U1, const P &>) {
                return crane_convert<U1>(a1);
              } else {
                throw std::logic_error("unreachable: inactive constructor "
                                       "field at this instantiation");
              }
            }()};
  }

  // CREATORS
  static SigT<A, P> existt(A x, P a1) { return {std::move(x), std::move(a1)}; }
};

template <typename M>
concept Symbols = requires {
  typename M::terminal;
  typename M::value;
};

struct ErasedAliasElementConversion {
  template <typename A> struct tree {
    // TYPES
    struct Leaf {};

    struct Node {
      std::shared_ptr<tree<A>> l;
      A x;
      std::shared_ptr<tree<A>> r;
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

    template <typename U>
    explicit tree(crane::source_node<tree<U>> _node)
        : v_([&](const tree<U> &_other) -> variant_t {
            if (std::holds_alternative<typename tree<U>::Leaf>(_other.v())) {
              return Leaf{};
            } else {
              const auto &[l, x, r] =
                  std::get<typename tree<U>::Node>(_other.v());
              return Node{
                  nullptr,
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const U &>) {
                      return crane_convert<A>(x);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  nullptr};
            }
          }(_node.value)) {}

    template <typename U>
    tree(const tree<U> &_other) : tree(crane::node_of(_other)) {
      crane::convert_children(
          *this, _other,
          [&](tree<A> &_to, const tree<U> &_from, auto &_pending) {
            if (auto *_src = std::get_if<typename tree<U>::Node>(&_from.v())) {
              if (_src->l) {
                std::get<Node>(_to.v_mut())
                    .l = std::make_shared<tree<A>>(crane::node_of(*_src->l));
                _pending.add(std::get<Node>(_to.v_mut()).l, _src->l);
              }
              if (_src->r) {
                std::get<Node>(_to.v_mut())
                    .r = std::make_shared<tree<A>>(crane::node_of(*_src->r));
                _pending.add(std::get<Node>(_to.v_mut()).r, _src->r);
              }
            }
          });
    }

    static tree<A> leaf() { return tree<A>(Leaf{}); }

    static tree<A> node(crane::shared_child_slot<tree<A>> l, A x,
                        crane::shared_child_slot<tree<A>> r) {
      return tree<A>(Node{l.take(), std::move(x), r.take()});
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
      crane::small_vector<std::shared_ptr<tree<A>>> _stack = {};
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
  };

  template <typename A, typename P, typename F>
  static P tree_rect(P leaf, F &&node, const tree<A> &t) {
    // _stack holds the calls still to run and the work left after each.
    struct _call {
      const tree<A> *t;
    };

    struct _after_first_tree_rect {
      std::shared_ptr<tree<A>> l;
      A x;
      const tree<A> *r;
    };

    struct _after_second_tree_rect {
      std::shared_ptr<tree<A>> l;
      A x;
      const tree<A> *r;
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
        const tree<A> &t = *std::get<_call>(_popped).t;
        _stack.pop_back();
        if (std::holds_alternative<typename tree<A>::Leaf>(t.v())) {
          _result = leaf;
        } else {
          const auto &[l, x, r] = std::get<typename tree<A>::Node>(t.v());
          _stack.emplace_back(_after_first_tree_rect{l, x, r.get()});
          _stack.emplace_back(_call{l.get()});
        }
      } else if (std::holds_alternative<_after_first_tree_rect>(_popped)) {
        const tree<A> &r = *std::get<_after_first_tree_rect>(_popped).r;
        auto [l, x, _] = std::move(std::get<_after_first_tree_rect>(_popped));
        _stack.pop_back();
        _stack.emplace_back(_after_second_tree_rect{std::move(l), std::move(x),
                                                    &r, std::move(_result)});
        _stack.emplace_back(_call{&r});
      } else {
        const tree<A> &r = *std::get<_after_second_tree_rect>(_popped).r;
        auto [l, x, _, tree_rect_result] =
            std::move(std::get<_after_second_tree_rect>(_popped));
        _stack.pop_back();
        _result =
            node(*l, std::move(tree_rect_result), x, r, std::move(_result));
      }
    }
    return _result;
  }

  template <typename A, typename P, typename F>
  static P tree_rec(P leaf, F &&node, const tree<A> &t) {
    return tree_rect<A, P>(std::move(leaf), node, t);
  }

  template <Symbols S> struct TokenDefs {
    using token = SigT<typename S::terminal, crane::obj>;

    static uint64_t count(const List<token> &x) { return x.length(); }

    static bool is_leaf(const tree<SigT<typename S::terminal, crane::obj>> &t) {
      if (std::holds_alternative<
              typename tree<SigT<typename S::terminal, crane::obj>>::Leaf>(
              t.v())) {
        return true;
      }
      return false;
    }

    static uint64_t
    left_length(const tree<SigT<typename S::terminal, crane::obj>> &t,
                uint64_t n) {
      const tree<SigT<typename S::terminal, crane::obj>> *cur_t = &t;
      while (const auto *n0 = std::get_if<
                 typename tree<SigT<typename S::terminal, crane::obj>>::Node>(
                 &cur_t->v())) {
        const auto &[l, _, _] = *n0;
        ++n;
        cur_t = l.get();
      }
      return n;
    }

    static uint64_t
    right_length(const tree<SigT<typename S::terminal, crane::obj>> &t,
                 uint64_t n) {
      const tree<SigT<typename S::terminal, crane::obj>> *cur_t = &t;
      while (const auto *n0 = std::get_if<
                 typename tree<SigT<typename S::terminal, crane::obj>>::Node>(
                 &cur_t->v())) {
        const auto &[_, _, r] = *n0;
        ++n;
        cur_t = r.get();
      }
      return n;
    }
  };

  struct Concrete {
    using terminal = bool;

    struct payload {
      // DATA
      uint64_t a0;

      // ACCESSORS
      payload clone() const { return {a0}; }

      // CREATORS
      static payload payload0(uint64_t a0) { return {a0}; }
    };

    template <typename P, typename F>
      requires std::is_invocable_r_v<P, F &, const uint64_t &>
    static P payload_rect(bool, F &&payload0, const payload &p) {
      const auto &[n] = p;
      return payload0(n);
    }

    template <typename P, typename F>
    static P payload_rec(bool _x, F &&payload0, const payload &p) {
      return payload_rect<P>(_x, payload0, p);
    }

    using value = payload;
  };

  using D = TokenDefs<Concrete>;
  [[gnu::used]] static inline const D::token token0 =
      SigT<Concrete::terminal, Concrete::value>::existt(
          true, Concrete::payload::payload0(1));
  static List<D::token> tokens(uint64_t n,
                               List<SigT<bool, Concrete::payload>> acc);
  static tree<D::token> left_tree(uint64_t n,
                                  tree<SigT<bool, Concrete::payload>> acc);
  static tree<D::token> right_tree(uint64_t n,
                                   tree<SigT<bool, Concrete::payload>> acc);
  static uint64_t
  count(const List<SigT<Concrete::terminal, Concrete::value>> &xs);
  static uint64_t left_length(const tree<SigT<bool, Concrete::payload>> &t);
  static uint64_t right_length(const tree<SigT<bool, Concrete::payload>> &t);
  static uint64_t list_run(uint64_t n);
  static uint64_t left_run(uint64_t n);
  static uint64_t right_run(uint64_t n);
};
