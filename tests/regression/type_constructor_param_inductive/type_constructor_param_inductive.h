#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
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

  static List<A> of(std::initializer_list<A> xs) {
    List<A> l = List<A>::nil();
    for (auto &x : std::views::reverse(xs)) {
      l = List<A>::cons(x, std::move(l));
    }
    return l;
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

struct TypeConstructorParamInductive {
  /// An inductive parameterised by a type {e constructor} emits a template
  /// template parameter that its instantiations do not satisfy.
  template <typename F, typename A> struct wrapped {
    // TYPES
    struct Wrap {
      crane::rebind_t<F, A> a0;
    };

    struct Pair2 {
      crane::rebind_t<F, A> a0;
      crane::rebind_t<F, A> a1;
    };

    using variant_t = std::variant<Wrap, Pair2>;
    using crane_family_tag = void;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    wrapped() {}

    explicit wrapped(Wrap _v) : v_(std::move(_v)) {}

    explicit wrapped(Pair2 _v) : v_(std::move(_v)) {}

    template <typename U0, typename U1>
    wrapped(const wrapped<U0, U1> &_other)
        : v_([&]() -> variant_t {
            if (std::holds_alternative<typename wrapped<U0, U1>::Wrap>(
                    _other.v())) {
              const auto &[a0] =
                  std::get<typename wrapped<U0, U1>::Wrap>(_other.v());
              return Wrap{[&]() -> F {
                if constexpr (crane_convertible<F, const U0 &>) {
                  return crane_convert<F>(a0);
                } else {
                  throw std::logic_error("unreachable: inactive constructor "
                                         "field at this instantiation");
                }
              }()};
            } else {
              const auto &[a0, a1] =
                  std::get<typename wrapped<U0, U1>::Pair2>(_other.v());
              return Pair2{
                  [&]() -> F {
                    if constexpr (crane_convertible<F, const U0 &>) {
                      return crane_convert<F>(a0);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }(),
                  [&]() -> F {
                    if constexpr (crane_convertible<F, const U0 &>) {
                      return crane_convert<F>(a1);
                    } else {
                      throw std::logic_error("unreachable: inactive "
                                             "constructor field at this "
                                             "instantiation");
                    }
                  }()};
            }
          }()) {}

    static wrapped<F, A> wrap(crane::rebind_t<F, A> a0) {
      return wrapped<F, A>(Wrap{std::move(a0)});
    }

    static wrapped<F, A> pair2(crane::rebind_t<F, A> a0,
                               crane::rebind_t<F, A> a1) {
      return wrapped<F, A>(Pair2{std::move(a0), std::move(a1)});
    }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename F, typename A, typename P, typename G, typename H>
    requires std::is_invocable_r_v<P, G &, const crane::rebind_t<F, A> &> &&
             std::is_invocable_r_v<P, H &, const crane::rebind_t<F, A> &,
                                   const crane::rebind_t<F, A> &>
  static P wrapped_rect(G &&wrap, H &&pair2, const wrapped<F, A> &w) {
    if (std::holds_alternative<typename wrapped<F, A>::Wrap>(w.v())) {
      const auto &[f] = std::get<typename wrapped<F, A>::Wrap>(w.v());
      return wrap(f);
    } else {
      const auto &[f, f0] = std::get<typename wrapped<F, A>::Pair2>(w.v());
      return pair2(f, f0);
    }
  }

  template <typename F, typename A, typename P, typename G, typename H>
  static P wrapped_rec(G &&wrap, H &&pair2, const wrapped<F, A> &w) {
    return wrapped_rect<F, A, P>(wrap, pair2, w);
  }

  static uint64_t size_list(const wrapped<List<crane::obj>, uint64_t> &w);
  static uint64_t
  size_opt(const wrapped<std::optional<crane::obj>, uint64_t> &w);
  static inline const uint64_t total =
      size_list(wrapped<List<crane::obj>, uint64_t>::wrap(
          List<uint64_t>::of({1, 2, 3}))) +
      size_list(wrapped<List<crane::obj>, uint64_t>::pair2(
          List<uint64_t>::cons(1, List<uint64_t>::nil()),
          List<uint64_t>::cons(2,
                               List<uint64_t>::cons(3,
                                                    List<uint64_t>::nil())))) +
      size_opt(wrapped<std::optional<crane::obj>, uint64_t>::wrap(
          std::make_optional<uint64_t>(UINT64_C(1)))) +
      size_opt(wrapped<std::optional<crane::obj>, uint64_t>::pair2(
          std::make_optional<uint64_t>(UINT64_C(1)),
          std::optional<uint64_t>()));
};
