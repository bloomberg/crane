#pragma once
/// @file

#include "crane_fn.h"
#include <atomic>
#include <cstddef>
#include <cstdint>
#include <initializer_list>
#include <memory>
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
};

struct DecodeList {
  struct instruction {
    // TYPES
    struct NOP {};

    struct LDM {
      uint64_t a0;
    };

    using variant_t = std::variant<NOP, LDM>;

  private:
    // DATA
    variant_t v_;

  public:
    // CREATORS
    instruction() {}

    explicit instruction(NOP _v) : v_(_v) {}

    explicit instruction(LDM _v) : v_(std::move(_v)) {}

    static instruction nop() { return instruction(NOP{}); }

    static instruction ldm(uint64_t a0) { return instruction(LDM{a0}); }

    // MANIPULATORS
    inline variant_t &v_mut() { return v_; }

    // ACCESSORS
    const variant_t &v() const { return v_; }
  };

  template <typename P, typename F>
    requires std::is_invocable_r_v<P, F &, const uint64_t &>
  static P instruction_rect(P nOP, F &&lDM, const instruction &i) {
    if (std::holds_alternative<instruction::NOP>(i.v())) {
      return nOP;
    }
    const auto &[n] = std::get<instruction::LDM>(i.v());
    return lDM(n);
  }

  template <typename P, typename F>
  static P instruction_rec(P nOP, F &&lDM, const instruction &i) {
    return instruction_rect<P>(std::move(nOP), lDM, i);
  }

  static instruction decode(uint64_t b1, uint64_t b2);
  static List<instruction> decode_list(const List<uint64_t> &bytes);
  static constexpr uint64_t t_empty = 0;
  static inline const uint64_t t_odd_tail = []() {
    auto &&_sv = decode_list(List<uint64_t>::of({0, 99, 42}));
    if (std::holds_alternative<List<instruction>::Nil>(_sv.v())) {
      return UINT64_C(0);
    } else {
      const auto &[i, l] = std::get<List<instruction>::Cons>(_sv.v());
      if (std::holds_alternative<instruction::LDM>(i.v())) {
        return UINT64_C(0);
      } else {
        if (std::holds_alternative<List<instruction>::Nil>(l->v())) {
          return UINT64_C(1);
        } else {
          return UINT64_C(0);
        }
      }
    }
  }();
  static inline const uint64_t t_pair_count =
      decode_list(List<uint64_t>::of({0, 1, 2, 3})).length();
  static inline const uint64_t t_single_pair =
      decode_list(List<uint64_t>::cons(
          0, List<uint64_t>::cons(7, List<uint64_t>::nil())))
          .length();
};
