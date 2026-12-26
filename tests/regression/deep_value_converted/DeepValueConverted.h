#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <stdexcept>
#include <type_traits>
#include <utility>
#include <variant>

#include "Datatypes.h"
#include "Specif.h"

namespace DeepValueConverted {
template <typename A> struct Tree;
template <typename M>
concept Symbols = requires {
  typename M::terminal;
  typename M::value;
};

template <typename A> struct Tree {
  // TYPES
  struct Leaf {};

  struct Node {
    std::shared_ptr<Tree<A>> l;
    A x;
    std::shared_ptr<Tree<A>> r;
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

  template <typename U>
  explicit Tree(crane::source_node<Tree<U>> _node)
      : v_([&](const Tree<U> &_other) -> variant_t {
          if (std::holds_alternative<typename Tree<U>::Leaf>(_other.v())) {
            return Leaf{};
          } else {
            const auto &[l, x, r] =
                std::get<typename Tree<U>::Node>(_other.v());
            return Node{
                nullptr,
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(x);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  Tree(const Tree<U> &_other) : Tree(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](Tree<A> &_to, const Tree<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename Tree<U>::Node>(&_from.v())) {
            if (_src->l) {
              std::get<Node>(_to.v_mut())
                  .l = std::make_shared<Tree<A>>(crane::node_of(*_src->l));
              _pending.add(std::get<Node>(_to.v_mut()).l, _src->l);
            }
            if (_src->r) {
              std::get<Node>(_to.v_mut())
                  .r = std::make_shared<Tree<A>>(crane::node_of(*_src->r));
              _pending.add(std::get<Node>(_to.v_mut()).r, _src->r);
            }
          }
        });
  }

  static Tree<A> leaf() { return Tree<A>(Leaf{}); }

  static Tree<A> node(crane::shared_child_slot<Tree<A>> l, A x,
                      crane::shared_child_slot<Tree<A>> r) {
    return Tree<A>(Node{l.take(), std::move(x), r.take()});
  }

  // MANIPULATORS
  ~Tree() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    if (std::holds_alternative<Leaf>(v_mut())) {
      return;
    }
    if (auto *_alt = std::get_if<Node>(&v_mut())) {
      if (!((_alt->l && _alt->l.use_count() == 1) ||
            (_alt->r && _alt->r.use_count() == 1))) {
        return;
      }
    }
    crane::small_vector<std::shared_ptr<Tree<A>>> _stack = {};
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

  Tree(const Tree &) = default;
  Tree &operator=(const Tree &) = default;
  Tree(Tree &&) = default;
  Tree &operator=(Tree &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }

  uint64_t left_length() const;
  uint64_t right_length() const;
};

template <Symbols S> struct TokenDefs {
  using token =
      typename Specif::template SigT<typename S::terminal, crane::obj>;

  static uint64_t count(const typename Datatypes::template List<token> &x) {
    return x.length();
  }

  static bool is_leaf(const Tree<
      typename Specif::template SigT<typename S::terminal, crane::obj>> &t) {
    if (std::holds_alternative<
            typename Tree<typename Specif::template SigT<typename S::terminal,
                                                         crane::obj>>::Leaf>(
            t.v())) {
      return true;
    }
    return false;
  }

  static uint64_t left_length(
      const Tree<
          typename Specif::template SigT<typename S::terminal, crane::obj>> &t,
      uint64_t n) {
    const Tree<typename Specif::template SigT<typename S::terminal,
                                              crane::obj>> *cur_t = &t;
    while (const auto *n0 =
               std::get_if<typename Tree<typename Specif::template SigT<
                   typename S::terminal, crane::obj>>::Node>(&cur_t->v())) {
      const auto &[l, _, _] = *n0;
      ++n;
      cur_t = l.get();
    }
    return n;
  }

  static uint64_t right_length(
      const Tree<
          typename Specif::template SigT<typename S::terminal, crane::obj>> &t,
      uint64_t n) {
    const Tree<typename Specif::template SigT<typename S::terminal,
                                              crane::obj>> *cur_t = &t;
    while (const auto *n0 =
               std::get_if<typename Tree<typename Specif::template SigT<
                   typename S::terminal, crane::obj>>::Node>(&cur_t->v())) {
      const auto &[_, _, r] = *n0;
      ++n;
      cur_t = r.get();
    }
    return n;
  }
};

struct Concrete {
  using terminal = bool;

  struct Payload {
    // DATA
    uint64_t a0;

    // ACCESSORS
    Payload clone() const { return {a0}; }

    // CREATORS
    static Payload payload0(uint64_t a0) { return {a0}; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P payload_rect(bool, F &&payload0, const Payload &p) {
    const auto &[n] = p;
    return payload0(n);
  }

  template <typename P, typename F>
  static P payload_rec(bool _x, F &&payload0, const Payload &p) {
    return payload_rect<P>(_x, payload0, p);
  }

  using value = Payload;
};

using D = TokenDefs<Concrete>;
extern const D::token token0;
Datatypes::List<D::token>
tokens(uint64_t n, Datatypes::List<Specif::SigT<bool, Concrete::Payload>> acc);
Tree<D::token> left_tree(uint64_t n,
                         Tree<Specif::SigT<bool, Concrete::Payload>> acc);
Tree<D::token> right_tree(uint64_t n,
                          Tree<Specif::SigT<bool, Concrete::Payload>> acc);
uint64_t
count(const Datatypes::List<Specif::SigT<Concrete::terminal,
                                         Concrete::value>> &xs);
uint64_t list_run(uint64_t n);
uint64_t left_run(uint64_t n);
uint64_t right_run(uint64_t n);

template <typename A> uint64_t Tree<A>::left_length() const {
  return D::left_length(*this, UINT64_C(0));
}

template <typename A> uint64_t Tree<A>::right_length() const {
  return D::right_length(*this, UINT64_C(0));
}
} // namespace DeepValueConverted
