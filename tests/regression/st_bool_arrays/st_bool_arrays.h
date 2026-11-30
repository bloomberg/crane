#pragma once

#include "crane_fn.h"
#include "obj.h"
#include "small_vector.h"
#include <atomic>
#include <crane_itree.h>
#include <crane_st.h>
#include <cstddef>
#include <cstdint>
#include <memory>
#include <span>
#include <stdexcept>
#include <string>
#include <string_view>
#include <utility>
#include <variant>
#include <vector>

template <typename A> struct List;
template <typename Err> struct ExceptE;
struct Err;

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

  template <typename CraneU>
  List(const List<CraneU> &_other)
      : v_([&]() -> variant_t {
          if (std::holds_alternative<typename List<CraneU>::Nil>(_other.v())) {
            return Nil{};
          } else {
            const auto &[a, l] =
                std::get<typename List<CraneU>::Cons>(_other.v());
            return Cons{
                [&]() -> A {
                  if constexpr (crane_convertible<A, const CraneU &>) {
                    return crane_convert<A>(a);
                  } else {
                    throw std::logic_error("unreachable: inactive constructor "
                                           "field at this instantiation");
                  }
                }(),
                (l ? std::make_shared<List<A>>(crane_convert<List<A>>(*l))
                   : nullptr)};
          }
        }()) {}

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

template <typename Err> struct ExceptE {
  // DATA
  Err a0;

  // ACCESSORS
  ExceptE<Err> clone() const { return {a0}; }

  template <typename CraneU> operator ExceptE<CraneU>() const {
    return {[&]() -> CraneU {
      if constexpr (crane_convertible<CraneU, const Err &>) {
        return crane_convert<CraneU>(a0);
      } else {
        throw std::logic_error("unreachable: inactive constructor field at "
                               "this instantiation");
      }
    }()};
  }

  // CREATORS
  static ExceptE<Err> Throw_(Err a0) { return {std::move(a0)}; }
};

struct Err {
  // DATA
  std::string x;

  // ACCESSORS
  Err clone() const { return {x}; }

  // CREATORS
  static Err error(std::string x) { return {std::move(x)}; }
};

struct ST {
  template <typename T2, typename T3, typename F2>
  static T3 for_each_with(const List<T2> &xs, const T3 &v, F2 &&f);
};

struct STBoolArrays {
  /// Counts the true cells among n from i: reads through
  /// const std::vector<bool>&.
  static uint64_t count_true(const std::vector<bool> &arr, uint64_t i,
                             uint64_t n);
  /// Sets n cells from i: a tail-recursive write loop through
  /// std::vector<bool>&.
  static void set_from(std::vector<bool> &arr, uint64_t i, uint64_t n);
  /// Marks cell n of a, then cell n - 1 of b, then of a ...
  /// down to 0: a loop swapping its two arrays at every turn, so a loop
  /// variable holding a view would be rebound.
  static void ping_pong(std::vector<bool> &a, std::vector<bool> &b, uint64_t n);
  /// ping_pong over arrays of nats, viewed by std::span.
  static void ping_pong_nat(std::span<uint64_t> a, std::span<uint64_t> b,
                            uint64_t n);
  /// Marks each cell xs names, through a closure.
  static void mark_all(std::shared_ptr<std::vector<bool>> arr,
                       const List<uint64_t> &xs);
  /// Writes through an alias of its array.
  static void through_alias(std::vector<bool> &arr);

  /// The first cell, generic in the element type.
  template <typename T1> static T1 first(std::span<const T1> arr) {
    return arr[0];
  }

  /// Flips cell i and returns the array, which escapes: it stays
  /// shared.
  static std::shared_ptr<std::vector<bool>>
  flip_keep(const std::shared_ptr<std::vector<bool>> &arr, uint64_t i);
  /// Drives every shape over two arrays of n cells.
  static std::pair<std::pair<List<bool>, List<bool>>, uint64_t>
  bools(uint64_t n);
  /// first at nat, and ping_pong_nat.
  static std::pair<std::pair<uint64_t, List<uint64_t>>, List<uint64_t>>
  nats(uint64_t n);
};

template <typename T2, typename T3, typename F2>
T3 ST::for_each_with(const List<T2> &xs, const T3 &v, F2 &&f) {
  // Loop replaces the tail recursion: each recursive call updates the loop
  // variables.
  T3 _loop_v = v;
  const List<T2> *_loop_xs = &xs;
  while (true) {
    if (std::holds_alternative<typename List<T2>::Nil>(_loop_xs->v())) {
      return _loop_v;
    } else {
      const auto &[a0, a1] = std::get<typename List<T2>::Cons>(_loop_xs->v());
      _loop_v = f(_loop_v, a0);
      _loop_xs = crane_raw(a1);
    }
  }
}
