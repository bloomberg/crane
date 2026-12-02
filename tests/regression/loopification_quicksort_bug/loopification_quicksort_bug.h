#pragma once
/// @file

#include "crane_fn.h"
#include "small_vector.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
#include <string>
#include <string_view>
#include <type_traits>
#include <utility>
#include <variant>

/// Polymorphic lists and some operations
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

  /// filter
  template <typename F0> List<A> filter(F0 &&f) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = List<A>::nil();
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[x, l0] = std::get<typename List<A>::Cons>(_sv.v());
        if (f(x)) {
          auto _cell = typename List<A>::Cons(x, nullptr);
          List<A> &_node =
              _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                     : _root.emplace(std::move(_cell));
          _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
          cur = l0.get();
          continue;
        }
        cur = l0.get();
        continue;
      }
    }
    return std::move(*_root);
  }

  /// Concatenation of two lists
  List<A> app(List<A> m) const {
    // Builds the result front to back: _write points at the empty tail the next
    // cell fills.
    std::optional<List<A>> _root{};
    std::shared_ptr<List<A>> *_write = nullptr;
    const List<A> *cur = this;
    while (true) {
      auto &&_sv = *cur;
      if (std::holds_alternative<typename List<A>::Nil>(_sv.v())) {
        auto _value = std::move(m);
        (_write ? *(*_write = std::make_shared<List<A>>(std::move(_value)))
                : _root.emplace(std::move(_value)));
        break;
      } else {
        const auto &[a, l1] = std::get<typename List<A>::Cons>(_sv.v());
        auto _cell = typename List<A>::Cons(a, nullptr);
        List<A> &_node =
            _write ? *(*_write = std::make_shared<List<A>>(std::move(_cell)))
                   : _root.emplace(std::move(_cell));
        _write = &std::get<typename List<A>::Cons>(_node.v_mut()).l;
        cur = l1.get();
        continue;
      }
    }
    return std::move(*_root);
  }
};

struct QuicksortFun {
  template <typename F1>
    requires std::is_invocable_r_v<List<uint64_t>, F1 &, List<uint64_t>>
  static List<uint64_t> quicksort_fun_functional(const List<uint64_t> &l,
                                                 F1 &&quicksort_fun0) {
    if (std::holds_alternative<List<uint64_t>::Nil>(l.v())) {
      return List<uint64_t>::nil();
    } else {
      const auto &[n, l0] = std::get<List<uint64_t>::Cons>(l.v());
      const List<uint64_t> &l0_value = *l0;
      return quicksort_fun0(l0_value.filter([=](uint64_t x) {
        return x < n;
      }))
                 .app(List<uint64_t>::cons(n, List<uint64_t>::nil()).app(
          quicksort_fun0(l0_value.filter([=](uint64_t x) { return n <= x; }))));
    }
  }

  static List<uint64_t> quicksort_fun(const List<uint64_t> &x);
  static std::string list_to_string_helper(const List<uint64_t> &l);
  static std::string list_to_string(const List<uint64_t> &l);
  [[gnu::used]] static inline const List<uint64_t> input_lst1 =
      List<uint64_t>::cons(
          UINT64_C(212498),
          List<uint64_t>::cons(
              UINT64_C(127),
              List<uint64_t>::cons(
                  UINT64_C(5981),
                  List<uint64_t>::cons(
                      UINT64_C(2749812),
                      List<uint64_t>::cons(
                          UINT64_C(74879),
                          List<uint64_t>::cons(
                              UINT64_C(126),
                              List<uint64_t>::cons(
                                  UINT64_C(4),
                                  List<uint64_t>::cons(
                                      UINT64_C(51),
                                      List<uint64_t>::cons(
                                          UINT64_C(2412),
                                          List<uint64_t>::cons(
                                              UINT64_C(10645),
                                              List<uint64_t>::nil()))))))))));
  static std::string test_quicksort_fun();
};
