#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <memory>
#include <optional>
#include <utility>
#include <variant>

#include "Datatypes.h"

namespace SepExtEponymousModuleInd {
template <typename A> struct Trie {
  // TYPES
  struct Leaf {};

  struct Branch {
    std::optional<A> t;
    std::shared_ptr<Trie<A>> t0;
    std::shared_ptr<Trie<A>> t1;
  };

  using variant_t = std::variant<Leaf, Branch>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Trie() {}

  explicit Trie(Leaf _v) : v_(_v) {}

  explicit Trie(Branch _v) : v_(std::move(_v)) {}

  template <typename U>
  explicit Trie(crane::source_node<Trie<U>> _node)
      : v_([&](const Trie<U> &_other) -> variant_t {
          if (std::holds_alternative<typename Trie<U>::Leaf>(_other.v())) {
            return Leaf{};
          } else {
            const auto &[t, t0, t1] =
                std::get<typename Trie<U>::Branch>(_other.v());
            return Branch{std::optional<A>(t), nullptr, nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  Trie(const Trie<U> &_other) : Trie(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other, [&](Trie<A> &_to, const Trie<U> &_from, auto &_pending) {
          if (auto *_src = std::get_if<typename Trie<U>::Branch>(&_from.v())) {
            if (_src->t0) {
              std::get<Branch>(_to.v_mut())
                  .t0 = std::make_shared<Trie<A>>(crane::node_of(*_src->t0));
              _pending.add(std::get<Branch>(_to.v_mut()).t0, _src->t0);
            }
            if (_src->t1) {
              std::get<Branch>(_to.v_mut())
                  .t1 = std::make_shared<Trie<A>>(crane::node_of(*_src->t1));
              _pending.add(std::get<Branch>(_to.v_mut()).t1, _src->t1);
            }
          }
        });
  }

  static Trie<A> leaf() { return Trie<A>(Leaf{}); }

  static Trie<A> branch(std::optional<A> t,
                        crane::shared_child_slot<Trie<A>> t0,
                        crane::shared_child_slot<Trie<A>> t1) {
    return Trie<A>(Branch{std::move(t), t0.take(), t1.take()});
  }

  // MANIPULATORS
  ~Trie() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    if (std::holds_alternative<Leaf>(v_mut())) {
      return;
    }
    if (auto *_alt = std::get_if<Branch>(&v_mut())) {
      if (!((_alt->t0 && _alt->t0.use_count() == 1) ||
            (_alt->t1 && _alt->t1.use_count() == 1))) {
        return;
      }
    }
    crane::small_vector<std::shared_ptr<Trie<A>>> _stack = {};
    auto _drain = [&](variant_t &_v) {
      if (auto *_alt = std::get_if<Branch>(&_v)) {
        if (_alt->t0 && _alt->t0.use_count() == 1) {
          _stack.push_back(std::move(_alt->t0));
        }
        if (_alt->t1 && _alt->t1.use_count() == 1) {
          _stack.push_back(std::move(_alt->t1));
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

struct UseTrie {
  using memo = Trie<std::optional<Datatypes::Nat>>;
};
} // namespace SepExtEponymousModuleInd
