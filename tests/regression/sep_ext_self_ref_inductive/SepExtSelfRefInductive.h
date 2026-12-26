#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

namespace SepExtSelfRefInductive {
template <typename M>
concept S = requires {
  typename M::t;
};

template <S X> struct HashTrie {
  template <typename V> struct Trie {
    // TYPES
    struct Empty {};

    struct Node {
      typename X::t k;
      V v_1;
      std::shared_ptr<Trie<V>> left;
      std::shared_ptr<Trie<V>> right;
    };

    using variant_t = std::variant<Empty, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Trie() {}

    explicit Trie(Empty _v) : v_(_v) {}

    explicit Trie(Node _v) : v_(std::move(_v)) {}

    template <typename U>
    explicit Trie(crane::source_node<Trie<U>> _node)
        : v_([&](const Trie<U> &_other) -> variant_t {
            if (std::holds_alternative<typename Trie<U>::Empty>(_other.v())) {
              return Empty{};
            } else {
              const auto &[k, v_1, left, right] =
                  std::get<typename Trie<U>::Node>(_other.v());
              return Node{
                  k,
                  [&]() -> V {
                    if constexpr (crane_convertible<V, const U &>) {
                      return crane_convert<V>(v_1);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  nullptr,
                  nullptr};
            }
          }(_node.value)) {}

    template <typename U>
    Trie(const Trie<U> &_other) : Trie(crane::node_of(_other)) {
      crane::convert_children(
          *this, _other,
          [&](Trie<V> &_to, const Trie<U> &_from, auto &_pending) {
            if (auto *_src = std::get_if<typename Trie<U>::Node>(&_from.v())) {
              if (_src->left) {
                std::get<Node>(_to.v_mut())
                    .left =
                    std::make_shared<Trie<V>>(crane::node_of(*_src->left));
                _pending.add(std::get<Node>(_to.v_mut()).left, _src->left);
              }
              if (_src->right) {
                std::get<Node>(_to.v_mut())
                    .right =
                    std::make_shared<Trie<V>>(crane::node_of(*_src->right));
                _pending.add(std::get<Node>(_to.v_mut()).right, _src->right);
              }
            }
          });
    }

    static Trie<V> empty() { return Trie<V>(Empty{}); }

    static Trie<V> node(typename X::t k, V v_1,
                        crane::shared_child_slot<Trie<V>> left,
                        crane::shared_child_slot<Trie<V>> right) {
      return Trie<V>(
          Node{std::move(k), std::move(v_1), left.take(), right.take()});
    }

    // MANIPULATORS
    ~Trie() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      if (std::holds_alternative<Empty>(v_mut())) {
        return;
      }
      if (auto *_alt = std::get_if<Node>(&v_mut())) {
        if (!((_alt->left && _alt->left.use_count() == 1) ||
              (_alt->right && _alt->right.use_count() == 1))) {
          return;
        }
      }
      crane::small_vector<std::shared_ptr<Trie<V>>> _stack = {};
      auto _drain = [&](variant_t &_v) {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->left && _alt->left.use_count() == 1) {
            _stack.push_back(std::move(_alt->left));
          }
          if (_alt->right && _alt->right.use_count() == 1) {
            _stack.push_back(std::move(_alt->right));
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

    Trie(const Trie &) = default;
    Trie &operator=(const Trie &) = default;
    Trie(Trie &&) = default;
    Trie &operator=(Trie &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename T2, typename F>
  static T2 Trie_rect(T2 empty0, F &&node, const Trie<T1> &t0) {
    if (std::holds_alternative<typename Trie<T1>::Empty>(t0.v())) {
      return empty0;
    }
    const auto &[k, v, left, right] = std::get<typename Trie<T1>::Node>(t0.v());
    return node(k, v, *left, Trie_rect<T1, T2>(empty0, node, *left), *right,
                Trie_rect<T1, T2>(empty0, node, *right));
  }

  template <typename T1, typename T2, typename F>
  static T2 Trie_rec(T2 empty0, F &&node, const Trie<T1> &t0) {
    return Trie_rect<T1, T2>(std::move(empty0), node, t0);
  }

  template <typename T1> static const Trie<T1> &empty() {
    static const Trie<T1> v = Trie<T1>::empty();
    return v;
  }

  template <typename T1> static bool is_empty(const Trie<T1> &t0) {
    if (std::holds_alternative<typename Trie<T1>::Empty>(t0.v())) {
      return true;
    }
    return false;
  }
};
} // namespace SepExtSelfRefInductive
