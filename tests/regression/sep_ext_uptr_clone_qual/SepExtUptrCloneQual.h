#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <initializer_list>
#include <memory>
#include <ranges>
#include <stdexcept>
#include <utility>
#include <variant>

namespace SepExtUptrCloneQual {
template <typename A> struct MyList;
template <typename M>
concept OrderedType = requires {
  typename M::t;
};

/// Simple self-recursive list inductive — generates unique_ptr\<MyList\<A\>\>
/// tails.
template <typename A> struct MyList {
  // TYPES
  struct Mynil {};

  struct Mycons {
    A a0;
    std::shared_ptr<MyList<A>> a1;
  };

  using variant_t = std::variant<Mynil, Mycons>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  MyList() {}

  explicit MyList(Mynil _v) : v_(_v) {}

  explicit MyList(Mycons _v) : v_(std::move(_v)) {}

  template <typename U>
  explicit MyList(crane::source_node<MyList<U>> _node)
      : v_([&](const MyList<U> &_other) -> variant_t {
          if (std::holds_alternative<typename MyList<U>::Mynil>(_other.v())) {
            return Mynil{};
          } else {
            const auto &[a0, a1] =
                std::get<typename MyList<U>::Mycons>(_other.v());
            return Mycons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const U &>) {
                    return crane_convert<A>(a0);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                nullptr};
          }
        }(_node.value)) {}

  template <typename U>
  MyList(const MyList<U> &_other) : MyList(crane::node_of(_other)) {
    crane::convert_children(
        *this, _other,
        [&](MyList<A> &_to, const MyList<U> &_from, auto &_pending) {
          if (auto *_src =
                  std::get_if<typename MyList<U>::Mycons>(&_from.v())) {
            if (_src->a1) {
              std::get<Mycons>(_to.v_mut())
                  .a1 = std::make_shared<MyList<A>>(crane::node_of(*_src->a1));
              _pending.add(std::get<Mycons>(_to.v_mut()).a1, _src->a1);
            }
          }
        });
  }

  static MyList<A> mynil() { return MyList<A>(Mynil{}); }

  static MyList<A> mycons(A a0, crane::shared_child_slot<MyList<A>> a1) {
    return MyList<A>(Mycons{std::move(a0), a1.take()});
  }

  static MyList<A> of(std::initializer_list<A> xs) {
    MyList<A> l = MyList<A>::mynil();
    for (auto &x : std::views::reverse(xs)) {
      l = MyList<A>::mycons(x, std::move(l));
    }
    return l;
  }

  // MANIPULATORS
  ~MyList() {
    // Release the children this node alone owns in a loop, not recursively, so
    // a deep value cannot overflow the stack.
    auto _next = [&](variant_t &_v) -> std::shared_ptr<MyList<A>> {
      if (auto *_alt = std::get_if<Mycons>(&_v)) {
        if (_alt->a1 && _alt->a1.use_count() == 1) {
          std::atomic_thread_fence(std::memory_order_acquire);
          return std::move(_alt->a1);
        }
      }
      return nullptr;
    };
    std::shared_ptr<MyList<A>> _cur = _next(v_mut());
    while (_cur) {
      _cur = _next(_cur->v_mut());
    }
  }

  MyList(const MyList &) = default;
  MyList &operator=(const MyList &) = default;
  MyList(MyList &&) = default;
  MyList &operator=(MyList &&) = default;

  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

template <OrderedType X> struct FMap {
  /// tail: extracts the unique_ptr tail field, triggering the clone expression.
  template <typename T1>
  static MyList<std::pair<typename X::t, T1>>
  tail(const MyList<std::pair<typename X::t, T1>> &l) {
    if (std::holds_alternative<
            typename MyList<std::pair<typename X::t, T1>>::Mynil>(l.v())) {
      return MyList<std::pair<typename X::t, T1>>::mynil();
    }
    const auto &[_, t0] =
        std::get<typename MyList<std::pair<typename X::t, T1>>::Mycons>(l.v());
    return *t0;
  }
};
} // namespace SepExtUptrCloneQual
