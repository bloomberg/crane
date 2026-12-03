#pragma once
/// @file
/// A section's value parameter declared before a class instance: the definition
/// takes the value first and the dictionary after it. A regular argument's
/// declared parameter was found by counting past the dictionaries as if they
/// led, so the value argument was typed at the instance's parameter and the
/// next at its neighbour's.

#include "crane_fn.h"
#include <atomic>
#include <concepts>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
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

  /// Concatenation of two lists.
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l1] = *c;
      auto _cell = Cons(a, nullptr);
      List<A> &_node =
          _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<Cons>(_node.v_mut()).l;
      cur = l1.get();
    }
    auto _value = std::move(m);
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

template <typename I, typename A>
concept Size = requires {
  { I::size(std::declval<A>()) } -> std::convertible_to<uint64_t>;
};

struct ValueSectionParamBeforeInstance {
  template <typename SizeI, typename A>
    requires Size<SizeI, A>
  static uint64_t size(const A &x) {
    return SizeI::size(x);
  }

  struct SizeNat {
    static constexpr uint64_t size(uint64_t n) { return n; }
  };

  static_assert(Size<SizeNat, uint64_t>);

  template <typename T1> struct SizeList {
    static uint64_t size(List<T1> a0) { return a0.length(); }
  };

  template <typename SizeI, typename A, typename F>
    requires Size<SizeI, A> && std::is_invocable_r_v<uint64_t, F &, uint64_t>
  static uint64_t measure(F &&step, const A &a) {
    return step(SizeI::size(a));
  }

  template <typename SizeI, typename A, typename F, typename G>
    requires Size<SizeI, A> && std::is_invocable_r_v<uint64_t, F &, uint64_t> &&
             std::is_invocable_r_v<A, G &, const A &, const A &>
  static uint64_t measure2(F &&step, G &&combine, const A &a, const A &b) {
    return step(SizeI::size(combine(a, b)));
  }

  static inline const uint64_t m_nat =
      measure<SizeNat, uint64_t>([](uint64_t n) { return n + 1; }, 4);
  static inline const uint64_t m_list =
      measure<SizeList<uint64_t>, List<uint64_t>>(
          [](uint64_t n) { return n + n; },
          List<uint64_t>::of({1, 2, 3}));
  static inline const uint64_t m2_nat = measure2<SizeNat, uint64_t>(
      [](uint64_t n) { return n * 3; },
      [](uint64_t _x0, uint64_t _x1) -> uint64_t { return _x0 + _x1; },
      2,
      5);
  static inline const uint64_t m2_list =
      measure2<SizeList<uint64_t>, List<uint64_t>>(
          [](uint64_t x) { return x + 1; },
          [](const List<uint64_t> &_x0, const auto &_x1) {
            return _x0.app(_x1);
          },
          List<uint64_t>::cons(1, List<uint64_t>::nil()),
          List<uint64_t>::cons(2,
                               List<uint64_t>::cons(3, List<uint64_t>::nil())));
};
