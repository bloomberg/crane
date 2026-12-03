#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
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

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, T1 &&, const A &>
  T1 fold_left(F &&f, T1 a0) const {
    const List<A> *cur = this;
    T1 cur_a0 = std::move(a0);
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[b, l0] = *c;
      cur = l0.get();
      cur_a0 = f(std::move(cur_a0), b);
    }
    return cur_a0;
  }

  template <typename T1, typename F>
    requires std::is_invocable_r_v<T1, F &, const A &>
  List<T1> map(F &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<T1>> _root{};
    std::shared_ptr<List<T1>> *_write = nullptr;
    const List<A> *cur = this;
    while (const auto *c = std::get_if<Cons>(&cur->v())) {
      const auto &[a, l0] = *c;
      auto _cell = typename List<T1>::Cons(f(a), nullptr);
      List<T1> &_node =
          _write ? *(*_write = std::make_shared<List<T1>>(std::move(_cell)))
                 : _root.emplace(std::move(_cell));
      _write = &std::get<typename List<T1>::Cons>(_node.v_mut()).l;
      cur = l0.get();
    }
    auto _value = List<T1>::nil();
    (_write ? *(*_write = std::make_shared<List<T1>>(std::move(_value)))
            : _root.emplace(std::move(_value)));
    return std::move(*_root);
  }
};

struct PartialApply {
  static List<uint64_t> inc_all(const List<uint64_t> &l);
  static List<std::pair<uint64_t, uint64_t>> tag_all(const List<uint64_t> &l);
  static List<std::optional<uint64_t>> wrap_all(const List<uint64_t> &l);
  static List<crane::fn<List<uint64_t>(List<uint64_t>)>>
  prepend_each(const List<uint64_t> &l);

  template <typename A> struct tagged {
    // DATA
    uint64_t a0;
    A a1;

    // ACCESSORS
    tagged<A> clone() const { return {a0, a1}; }

    // CREATORS
    static tagged<A> tag(uint64_t a0, A a1) { return {a0, std::move(a1)}; }
  };

  template <typename A, typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &, const A &>
  static P tagged_rect(F &&tag, const tagged<A> &t) {
    const auto &[n, a] = t;
    return tag(n, a);
  }

  template <typename A, typename P, typename F>
  static P tagged_rec(F &&tag, const tagged<A> &t) {
    return tagged_rect<A, P>(tag, t);
  }

  static List<tagged<bool>> tag_with(uint64_t n, const List<bool> &l);
  static List<std::pair<uint64_t, std::pair<uint64_t, uint64_t>>>
  double_tag(const List<uint64_t> &l);
  static uint64_t sum_with_init(uint64_t init, const List<uint64_t> &l);
  static inline const List<uint64_t> test_inc =
      inc_all(List<uint64_t>::of({1, 2, 3}));
  static inline const List<std::pair<uint64_t, uint64_t>> test_tag =
      tag_all(List<uint64_t>::of({10, 20, 30}));
  static inline const List<std::optional<uint64_t>> test_wrap =
      wrap_all(List<uint64_t>::of({5, 6, 7}));
  static inline const List<tagged<bool>> test_tag_with =
      tag_with(99, List<bool>::of({true, false, true}));
  static inline const uint64_t test_sum =
      sum_with_init(100, List<uint64_t>::of({1, 2, 3}));
};
