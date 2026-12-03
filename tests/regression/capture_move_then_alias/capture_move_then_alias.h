#pragma once
/// @file
/// Found by Ephyra (round 23, under SharedVariant; reduced without it). A
/// closure reads both a pair `pp` and `sb := snd pp`.
///
/// Expected: `result = 2` (both elements pass the filter).
///
/// Fixed: a segfault (wrong value 0 under SharedVariant). `sb` was bound as a
/// reference into the pair, `const Sum<...> &sb = pp.second;`, while the
/// closure's init-captures were `pp = std::move(pp), sb = std::move(sb)`: `pp`
/// was moved first, so `sb` copied the moved-from `pp.second`. The pass binding
/// a member copy by reference (Simplify.bind_by_reference) checked that nothing
/// later moves from `pp`, but did not count a lambda taking `pp` into its
/// capture by move; it does now, so `sb` stays a copy.

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
#include <optional>
#include <ranges>
#include <utility>
#include <variant>

/// `sum A B`, written `A + B`, is the disjoint sum of `A` and `B`.
template <typename A, typename B> struct Sum {
  // TYPES
  struct Inl {
    A a0;
  };

  struct Inr {
    B a0;
  };

  using variant_t = std::variant<Inl, Inr>;

private:
  // DATA
  variant_t v_;

public:
  // CREATORS
  Sum() {}

  explicit Sum(Inl _v) : v_(std::move(_v)) {}

  explicit Sum(Inr _v) : v_(std::move(_v)) {}

  static Sum<A, B> inl(A a0) { return Sum<A, B>(Inl{std::move(a0)}); }

  static Sum<A, B> inr(B a0) { return Sum<A, B>(Inr{std::move(a0)}); }

  // MANIPULATORS
  inline variant_t &v_mut() { return v_; }

  // ACCESSORS
  const variant_t &v() const { return v_; }
};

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

  /// `filter`.
  template <typename F> List<A> filter(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[x, l0] = *c;
      if (f(x)) {
        auto _cell = Cons(x, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<Cons>(_node.v_mut()).l;
      }
      cur = l0.get();
    }
    auto _value = List<A>::nil();
    (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }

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

struct CaptureMoveThenAlias {
  static inline const uint64_t result = []() {
    return []() {
      std::pair<uint64_t, Sum<List<uint64_t>, uint64_t>> pp =
          std::make_pair(UINT64_C(0), Sum<List<uint64_t>, uint64_t>::inl(
                                          List<uint64_t>::of({1, 2, 3})));
      Sum<List<uint64_t>, uint64_t> sb = pp.second;
      return List<std::optional<bool>>::cons(
          std::optional<bool>(),
          List<std::optional<bool>>::cons(std::make_optional<bool>(true),
                                          List<std::optional<bool>>::nil()))
          .filter([=, pp = std::move(pp), sb = std::move(sb)](
              std::optional<bool>) -> bool {
            if (std::holds_alternative<Sum<List<uint64_t>, uint64_t>::Inl>(
                    sb.v())) {
              const auto &[l] =
                  std::get<Sum<List<uint64_t>, uint64_t>::Inl>(sb.v());
              return l.length() == UINT64_C(3);
            } else {
              const auto &[_, _] = pp;
              return false;
            }
          })
          .length();
    }();
  }();
};
