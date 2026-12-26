#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <memory>
#include <stdexcept>
#include <utility>
#include <variant>

namespace SepExtQualifiedRaw {
template <typename M>
concept OrderedType = requires {
  typename M::t;
};

template <OrderedType X> struct Make {
  template <typename A> struct Fmap {
    // TYPES
    struct Empty {};

    struct Node {
      typename X::t a0;
      A a1;
      std::shared_ptr<Fmap<A>> a2;
    };

    using variant_t = std::variant<Empty, Node>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    Fmap() {}

    explicit Fmap(Empty _v) : v_(_v) {}

    explicit Fmap(Node _v) : v_(std::move(_v)) {}

    template <typename U>
    explicit Fmap(crane::source_node<Fmap<U>> _node)
        : v_([&](const Fmap<U> &_other) -> variant_t {
            if (std::holds_alternative<typename Fmap<U>::Empty>(_other.v())) {
              return Empty{};
            } else {
              const auto &[a0, a1, a2] =
                  std::get<typename Fmap<U>::Node>(_other.v());
              return Node{
                  a0,
                  [&]() -> A {
                    if constexpr (crane_convertible<A, const U &>) {
                      return crane_convert<A>(a1);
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
    Fmap(const Fmap<U> &_other) : Fmap(crane::node_of(_other)) {
      crane::convert_children(
          *this, _other,
          [&](Fmap<A> &_to, const Fmap<U> &_from, auto &_pending) {
            if (auto *_src = std::get_if<typename Fmap<U>::Node>(&_from.v())) {
              if (_src->a2) {
                std::get<Node>(_to.v_mut())
                    .a2 = std::make_shared<Fmap<A>>(crane::node_of(*_src->a2));
                _pending.add(std::get<Node>(_to.v_mut()).a2, _src->a2);
              }
            }
          });
    }

    static Fmap<A> empty() { return Fmap<A>(Empty{}); }

    static Fmap<A> node(typename X::t a0, A a1,
                        crane::shared_child_slot<Fmap<A>> a2) {
      return Fmap<A>(Node{std::move(a0), std::move(a1), a2.take()});
    }

    // MANIPULATORS
    ~Fmap() {
      // Release the children this node alone owns in a loop, not recursively,
      // so a deep value cannot overflow the stack.
      auto _next = [&](variant_t &_v) -> std::shared_ptr<Fmap<A>> {
        if (auto *_alt = std::get_if<Node>(&_v)) {
          if (_alt->a2 && _alt->a2.use_count() == 1) {
            std::atomic_thread_fence(std::memory_order_acquire);
            return std::move(_alt->a2);
          }
        }
        return nullptr;
      };
      std::shared_ptr<Fmap<A>> _cur = _next(v_mut());
      while (_cur) {
        _cur = _next(_cur->v_mut());
      }
    }

    Fmap(const Fmap &) = default;
    Fmap &operator=(const Fmap &) = default;
    Fmap(Fmap &&) = default;
    Fmap &operator=(Fmap &&) = default;

    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename T1, typename T2, typename F>
  static T2 fmap_rect(T2 empty, F &&node, const Fmap<T1> &f) {
    if (std::holds_alternative<typename Fmap<T1>::Empty>(f.v())) {
      return empty;
    }
    const auto &[t0, a, f0] = std::get<typename Fmap<T1>::Node>(f.v());
    return node(t0, a, *f0, fmap_rect<T1, T2>(std::move(empty), node, *f0));
  }

  template <typename T1, typename T2, typename F>
  static T2 fmap_rec(T2 empty, F &&node, const Fmap<T1> &f) {
    return fmap_rect<T1, T2>(std::move(empty), node, f);
  }

  template <typename T1> static bool is_empty(const Fmap<T1> &m) {
    if (std::holds_alternative<typename Fmap<T1>::Empty>(m.v())) {
      return true;
    }
    return false;
  }
};
} // namespace SepExtQualifiedRaw
