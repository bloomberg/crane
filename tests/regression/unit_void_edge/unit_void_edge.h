#pragma once
/// @file
/// Edge cases for unit→void extraction.

#include "crane_fn.h"
#include <atomic>
#include <cstdint>
#include <memory>
#include <optional>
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
};

struct UnitVoidEdge {
  static void return_unit(uint64_t _x);
  static inline const uint64_t let_bind_void_call = []() {
    return_unit(5);
    return UINT64_C(42);
  }();
  static void count_down(uint64_t n);

  template <typename F>
    requires std::is_invocable_r_v<void, F &, uint64_t &>
  static void apply_unit_fn(F &&f, uint64_t x) {
    f(x);
  }

  template <typename F> static uint64_t map_to_unit(F &&, uint64_t) {
    return 42;
  }

  template <typename A> static A id(A x) { return x; }

  static inline const std::monostate id_unit = []() {
    id<std::monostate>(std::monostate{});
    return std::monostate{};
  }();
  static void id_unit_fn(uint64_t _x);
  static constexpr uint64_t nested_lets = 42;
  static inline const std::optional<std::monostate> unit_some =
      std::make_optional<std::monostate>(std::monostate{});
  static inline const std::optional<std::monostate> unit_none =
      std::optional<std::monostate>();
  static uint64_t match_option_unit(std::optional<std::monostate> o);
  static std::optional<std::monostate> return_some_tt(uint64_t n);
  static void unit_chain();
  static void helper_void(uint64_t _x);
  static uint64_t use_helper(uint64_t n);
  static uint64_t match_unit_nontail();
  static void unit_to_unit_with_work();
  static void seq_voids(uint64_t _x);
  static void conditional_unit(bool b);

  template <typename A> static uint64_t poly_take(const A &) { return 42; }

  static inline const uint64_t take_tt =
      poly_take<std::monostate>(std::monostate{});
  static inline const List<std::monostate> unit_list =
      List<std::monostate>::cons(
          std::monostate{}, List<std::monostate>::cons(
                                std::monostate{}, List<std::monostate>::nil()));
  static uint64_t double_match_unit();

  template <typename F> static void apply_and_discard(F &&f, uint64_t n) {
    apply_unit_fn(f, n);
  }

  static inline const std::monostate test_apply_discard = []() {
    apply_and_discard(
        [](const uint64_t &_wa0) {
          return_unit(_wa0);
          return std::monostate{};
        },
        42);
    return std::monostate{};
  }();

  struct tagged_nat {
    uint64_t tn_value;
  };

  static tagged_nat make_tagged(uint64_t n);
  static uint64_t get_value(const tagged_nat &t);
  static inline const uint64_t test_record_unit = []() {
    tagged_nat t = make_tagged(99);
    return get_value(t);
  }();
  static void make_callback(uint64_t n);
  static inline const std::monostate test_make_callback = []() {
    make_callback(5);
    return std::monostate{};
  }();

  template <typename F, typename G>
  static void multi_void_callbacks(F &&, G &&, uint64_t, bool) {}

  static void dummy_bool_void(bool _x);
  static inline const std::monostate test_multi_cb = []() {
    multi_void_callbacks(
        [](const uint64_t &_wa0) {
          return_unit(_wa0);
          return std::monostate{};
        },
        [](const bool &_wa0) {
          dummy_bool_void(_wa0);
          return std::monostate{};
        },
        7,
        true);
    return std::monostate{};
  }();
  static inline const uint64_t test_let_bind = let_bind_void_call;
  static constexpr std::monostate test_count_down = std::monostate{};
  static inline const std::monostate test_apply = []() {
    apply_unit_fn(
        [](const uint64_t &_wa0) {
          return_unit(_wa0);
          return std::monostate{};
        },
        5);
    return std::monostate{};
  }();
  static inline const uint64_t test_map = map_to_unit(
      [](const uint64_t &_wa0) {
        return_unit(_wa0);
        return std::monostate{};
      },
      5);
  static inline const uint64_t test_nested = nested_lets;
  static inline const uint64_t test_match_some = match_option_unit(unit_some);
  static inline const uint64_t test_match_none = match_option_unit(unit_none);
  static inline const std::optional<std::monostate> test_return_some =
      return_some_tt(1);
  static inline const uint64_t test_use_helper = use_helper(7);
  static inline const uint64_t test_match_nontail = match_unit_nontail();
  static inline const uint64_t test_double_match = double_match_unit();
  static inline const uint64_t test_take_tt = take_tt;
};
