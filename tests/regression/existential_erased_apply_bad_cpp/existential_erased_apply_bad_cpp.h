#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <stdexcept>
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

struct ExistentialErasedApplyBadCpp {
  /// `ExistentialErasedApplyBadCpp::dyn` packages a value with a consumer for
  /// it, hiding the value's type. The quantified `A` has no C++ counterpart, so
  /// both the value field and the consumer's argument erase to `std::any`.
  ///
  /// The consumer is emitted with the erased signature it actually has --
  /// `const std::any &` in, `uint64_t` out. For the identity `fun k => k` the
  /// erased `std::any` used to be returned directly, with no `any_cast` back to
  /// the concrete return type:
  ///
  /// [](const std::any \&k) -\> uint64_t { return k; }
  ///
  /// which does not compile. The other two consumers were already fine: they
  /// use their argument at a site with a known expected type (`.first`, a
  /// method call), which is where the cast was being inserted. A bare `return`
  /// has no such site, so the lambda's declared return type is now threaded
  /// through as the expected type there.
  struct dyn {
    // DATA
    crane::obj a0;
    crane::fn<uint64_t(crane::obj)> a1;

    // ACCESSORS
    dyn clone() const { return {a0, a1}; }

    // CREATORS
    static dyn dyn0(crane::obj a0, crane::fn<uint64_t(crane::obj)> a1) {
      return {std::move(a0), std::move(a1)};
    }
  };

  template <typename P, typename F> static P dyn_rect(F &&dyn0, const dyn &d) {
    const auto &[a, n] = d;
    return crane_any_cast<P>(dyn0(a, n));
  }

  template <typename P, typename F> static P dyn_rec(F &&dyn0, const dyn &d) {
    return dyn_rect<P>(dyn0, d);
  }

  static uint64_t force(const dyn &d);
  static List<dyn> mk(uint64_t n);
  static uint64_t total(const List<dyn> &l);
  static uint64_t run(uint64_t n);
};
